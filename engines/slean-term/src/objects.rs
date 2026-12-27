//! Which object of Lean's a row of a term table is: the constructor, what each of its fields is, and what goes into its word.
//!
//! Two make them. An import makes them in the heap, each from its parts' objects; a page that's made when somebody reads it writes their
//! bytes, a field being the address where a part lies or will lie (spec 017 FR83). Both go through these functions, which are generic in
//! what a field is and so can't tell the two apart: whatever is wrong with an object here is wrong in both. Whoever wants the word
//! alone goes through them as well, with fields that are nothing.

use crate::{
    ExprId, ExprView, LevelId, LevelView, LevelsId, MDataId, NameId, NameNumber, NameView, NatId,
    NatValue, StrId,
};
use slean_base::names::BIG_NUMBER_HASH;
use slean_base::term_data::{Levels, TooBig};
use slean_base::term_objects::{self as ctors, Ctor};

/// Who makes the objects of levels: what each part of a row is to it.
pub trait MakesLevels {
    /// What a field is.
    type Field;
    /// What comes of a row's object.
    type Made;
    /// Why there's none.
    type Error;

    /// The name `n`, and its hash.
    fn hashed_name(&mut self, n: NameId) -> Result<(Self::Field, u64), Self::Error>;
    /// The level `l`, and its word.
    fn level(&mut self, l: LevelId) -> Result<(Self::Field, u64), Self::Error>;
    /// The row's object.
    fn make<const N: usize>(&mut self, made: Ctor<Self::Field, N>) -> Self::Made;
    /// The row's term is too big for Lean.
    fn too_big(&mut self, why: TooBig) -> Self::Error;
}

/// Who makes those of names.
pub trait MakesNames: MakesLevels {
    /// The text `s`, and its hash.
    fn text(&mut self, s: StrId) -> Result<(Self::Field, u64), Self::Error>;
    /// The number `n`.
    fn number(&mut self, n: Number) -> Result<Self::Field, Self::Error>;
}

/// Who makes those of expressions.
pub trait MakesExprs: MakesNames {
    /// The name `n`, whose hash isn't needed.
    fn name(&mut self, n: NameId) -> Result<Self::Field, Self::Error>;
    /// The list of levels `ls`, and what their words bring into a constant's.
    fn levels(&mut self, ls: LevelsId) -> Result<(Self::Field, Levels), Self::Error>;
    /// The expression `e`, and its word. (Those of a row are asked for from the last one to the first.)
    fn expr(&mut self, e: ExprId) -> Result<(Self::Field, u64), Self::Error>;
    /// The hash of the literal `n` ([`slean_base::term_data::nat_literal`]).
    fn literal_hash(&mut self, n: NatId) -> Result<u64, Self::Error>;
    /// The byte array that `digits` say ([`crate::bytes_of_hex`]), and its hash.
    fn byte_array(&mut self, digits: StrId) -> Result<(Self::Field, u64), Self::Error>;
    /// The metadata `m`.
    fn mdata(&mut self, m: MDataId) -> Result<Self::Field, Self::Error>;
    /// The literal that the row's expression has for its field.
    fn literal(&mut self, made: Ctor<Self::Field, 1>) -> Self::Field;
}

/// A number that a row has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Number {
    /// An index: a scalar, always.
    Index(u32),
    /// The last part of a name.
    Name(NameNumber),
    /// A literal.
    Nat(NatValue),
}

/// The object of a name's row; `None` for the anonymous name, a scalar.
#[inline]
pub fn name<M: MakesNames>(m: &mut M, view: NameView) -> Result<Option<M::Made>, M::Error> {
    let made = match view {
        NameView::Anonymous => return Ok(None),
        NameView::Str(p, s) => {
            let ((p, of_p), (s, of_s)) = (m.hashed_name(p)?, m.text(s)?);
            ctors::name_str(p, s, of_p, of_s)
        }
        NameView::Num(p, n) => {
            let of_n = n.small().unwrap_or(BIG_NUMBER_HASH);
            let ((p, of_p), n) = (m.hashed_name(p)?, m.number(Number::Name(n))?);
            ctors::name_num(p, n, of_p, of_n)
        }
    };
    Ok(Some(m.make(made)))
}

/// The object of a level's row; `None` for the level zero, a scalar.
#[inline]
pub fn level<M: MakesLevels>(m: &mut M, view: LevelView) -> Result<Option<M::Made>, M::Error> {
    Ok(Some(match view {
        LevelView::Zero => return Ok(None),
        LevelView::Succ(a) => {
            let (a, of) = m.level(a)?;
            let made = ctors::level_succ(a, of).map_err(|why| m.too_big(why))?;
            m.make(made)
        }
        LevelView::Max(a, b) => {
            let ((a, of_a), (b, of_b)) = (m.level(a)?, m.level(b)?);
            let made = ctors::level_max(a, b, of_a, of_b).map_err(|why| m.too_big(why))?;
            m.make(made)
        }
        LevelView::IMax(a, b) => {
            let ((a, of_a), (b, of_b)) = (m.level(a)?, m.level(b)?);
            let made = ctors::level_imax(a, b, of_a, of_b).map_err(|why| m.too_big(why))?;
            m.make(made)
        }
        LevelView::Param(n) => {
            let (n, of) = m.hashed_name(n)?;
            m.make(ctors::level_param(n, of))
        }
        LevelView::MVar(n) => {
            let (n, of) = m.hashed_name(n)?;
            m.make(ctors::level_mvar(n, of))
        }
    }))
}

/// The object of an expression's row.
#[inline(always)]
pub fn expr<M: MakesExprs>(m: &mut M, view: ExprView) -> Result<M::Made, M::Error> {
    Ok(match view {
        ExprView::BVar(i) => {
            let index = m.number(Number::Index(i))?;
            let made = ctors::expr_bvar(index, i.into()).map_err(|why| m.too_big(why))?;
            m.make(made)
        }
        ExprView::FVar(f) => {
            // (a free variable's row is its name's)
            let (n, of) = m.hashed_name(NameId(f.0))?;
            m.make(ctors::expr_fvar(n, of))
        }
        ExprView::MVar(n) => {
            let (n, of) = m.hashed_name(n)?;
            m.make(ctors::expr_mvar(n, of))
        }
        ExprView::Sort(l) => {
            let (l, of) = m.level(l)?;
            m.make(ctors::expr_sort(l, of))
        }
        ExprView::Const(n, ls) => {
            let ((n, of_n), (ls, of_ls)) = (m.hashed_name(n)?, m.levels(ls)?);
            m.make(ctors::expr_const(n, ls, of_n, of_ls))
        }
        ExprView::App(f, a) => {
            let ((a, of_a), (f, of_f)) = (m.expr(a)?, m.expr(f)?);
            m.make(ctors::expr_app(f, a, of_f, of_a))
        }
        ExprView::Lam(n, t, b, info) => {
            let ((b, of_b), (t, of_t), n) = (m.expr(b)?, m.expr(t)?, m.name(n)?);
            m.make(ctors::expr_lam(n, t, b, info as u8, of_t, of_b))
        }
        ExprView::Pi(n, t, b, info) => {
            let ((b, of_b), (t, of_t), n) = (m.expr(b)?, m.expr(t)?, m.name(n)?);
            m.make(ctors::expr_forall(n, t, b, info as u8, of_t, of_b))
        }
        ExprView::Let(n, t, v, b, nondep) => {
            let ((b, of_b), (v, of_v)) = (m.expr(b)?, m.expr(v)?);
            let ((t, of_t), n) = (m.expr(t)?, m.name(n)?);
            m.make(ctors::expr_let(n, [t, v, b], nondep, [of_t, of_v, of_b]))
        }
        ExprView::Nat(n) => {
            let of = match n {
                NatValue::Small(n) => n,
                NatValue::Big(n) => m.literal_hash(n)?,
            };
            let number = m.number(Number::Nat(n))?;
            let literal = m.literal(ctors::literal_nat(number));
            m.make(ctors::expr_lit(literal, of))
        }
        ExprView::Str(s) => {
            let (s, of) = m.text(s)?;
            let literal = m.literal(ctors::literal_str(s));
            m.make(ctors::expr_lit(literal, of))
        }
        ExprView::Bytes(digits) => {
            let (bytes, of) = m.byte_array(digits)?;
            let literal = m.literal(ctors::literal_bytes(bytes));
            m.make(ctors::expr_lit(literal, of))
        }
        ExprView::MData(d, e) => {
            let (d, (e, of)) = (m.mdata(d)?, m.expr(e)?);
            m.make(ctors::expr_mdata(d, e, of))
        }
        ExprView::Proj(s, i, e) => {
            let ((s, of_s), (e, of_e)) = (m.hashed_name(s)?, m.expr(e)?);
            let index = m.number(Number::Index(i))?;
            m.make(ctors::expr_proj(s, index, e, [of_s, i.into(), of_e]))
        }
    })
}
