//! What Lean's constructors of names, universe levels and expressions make: which constructor it is, its fields in their order, the
//! word that Lean keeps beside them ([`term_data`]), and a binder's or a `let`'s byte.
//!
//! `F` is what a field is to whoever asks. Lean's constructors (`lean_types::computed`) give objects, and put them into one of the
//! heap's; a pack's page that's made when somebody reads it (`slean-pages`, spec 017 FR83) gives the addresses of objects that may not be
//! there yet; and who wants the word alone gives nothing. So the order of the fields is written once, here, and none of these
//! functions can look into a field: what they make of `F`'s fields is, field by field, what they make of any other's.

use crate::hash::mix_hash;
use crate::term_data::{self, Levels, TooBig};

/// The object of constructor `tag`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ctor<F, const N: usize> {
    pub tag: u8,
    pub fields: [F; N],
    /// Behind the fields: a name's hash, a level's or an expression's word. A literal and a list's cell have none.
    pub word: Option<u64>,
    /// Behind the word.
    pub byte: Option<u8>,
}

#[inline(always)]
fn with_word<F, const N: usize>(tag: u8, fields: [F; N], word: u64) -> Ctor<F, N> {
    Ctor {
        tag,
        fields,
        word: Some(word),
        byte: None,
    }
}

#[inline(always)]
fn alone<F, const N: usize>(tag: u8, fields: [F; N]) -> Ctor<F, N> {
    Ctor {
        tag,
        fields,
        word: None,
        byte: None,
    }
}

impl<F, const N: usize> Ctor<F, N> {
    #[inline(always)]
    fn and(self, byte: u8) -> Ctor<F, N> {
        Ctor {
            byte: Some(byte),
            ..self
        }
    }
}

/// `Name.str prefix text`, of the prefix's hash and the text's.
#[inline(always)]
pub fn name_str<F>(prefix: F, text: F, of_prefix: u64, of_text: u64) -> Ctor<F, 2> {
    with_word(1, [prefix, text], mix_hash(of_prefix, of_text))
}

/// `Name.num prefix number`, of the prefix's hash and what `Name.hash` takes for the number.
#[inline(always)]
pub fn name_num<F>(prefix: F, number: F, of_prefix: u64, of_number: u64) -> Ctor<F, 2> {
    with_word(2, [prefix, number], mix_hash(of_prefix, of_number))
}

// Levels, of their parts' words and of names' hashes. (`Level.zero` is a scalar.)

/// `Level.succ u`.
#[inline(always)]
pub fn level_succ<F>(u: F, of_u: u64) -> Result<Ctor<F, 1>, TooBig> {
    Ok(with_word(1, [u], term_data::level_succ(of_u)?))
}

/// `Level.max u v`.
#[inline(always)]
pub fn level_max<F>(u: F, v: F, of_u: u64, of_v: u64) -> Result<Ctor<F, 2>, TooBig> {
    Ok(with_word(2, [u, v], term_data::level_max(of_u, of_v)?))
}

/// `Level.imax u v`.
#[inline(always)]
pub fn level_imax<F>(u: F, v: F, of_u: u64, of_v: u64) -> Result<Ctor<F, 2>, TooBig> {
    Ok(with_word(3, [u, v], term_data::level_imax(of_u, of_v)?))
}

/// `Level.param name`.
#[inline(always)]
pub fn level_param<F>(name: F, of_name: u64) -> Ctor<F, 1> {
    with_word(4, [name], term_data::level_param(of_name))
}

/// `Level.mvar ⟨name⟩`: a structure of one field is that field.
#[inline(always)]
pub fn level_mvar<F>(name: F, of_name: u64) -> Ctor<F, 1> {
    with_word(5, [name], term_data::level_mvar(of_name))
}

/// `List.cons head tail`. (`List.nil` is a scalar.)
#[inline(always)]
pub fn cons<F>(head: F, tail: F) -> Ctor<F, 2> {
    alone(1, [head, tail])
}

// Expressions, of their parts' words and of names' hashes.

/// `Expr.bvar index`.
#[inline(always)]
pub fn expr_bvar<F>(index: F, of_index: u64) -> Result<Ctor<F, 1>, TooBig> {
    Ok(with_word(0, [index], term_data::expr_bvar(of_index)?))
}

/// `Expr.fvar ⟨name⟩`.
#[inline(always)]
pub fn expr_fvar<F>(name: F, of_name: u64) -> Ctor<F, 1> {
    with_word(1, [name], term_data::expr_fvar(of_name))
}

/// `Expr.mvar ⟨name⟩`.
#[inline(always)]
pub fn expr_mvar<F>(name: F, of_name: u64) -> Ctor<F, 1> {
    with_word(2, [name], term_data::expr_mvar(of_name))
}

/// `Expr.sort u`.
#[inline(always)]
pub fn expr_sort<F>(u: F, of_u: u64) -> Ctor<F, 1> {
    with_word(3, [u], term_data::expr_sort(of_u))
}

/// `Expr.const name us`.
#[inline(always)]
pub fn expr_const<F>(name: F, us: F, of_name: u64, of_us: Levels) -> Ctor<F, 2> {
    with_word(4, [name, us], term_data::expr_const(of_name, of_us))
}

/// `Expr.app f a`.
#[inline(always)]
pub fn expr_app<F>(f: F, a: F, of_f: u64, of_a: u64) -> Ctor<F, 2> {
    with_word(5, [f, a], term_data::expr_app(of_f, of_a))
}

/// `Expr.lam name type body info`.
#[inline(always)]
pub fn expr_lam<F>(name: F, ty: F, body: F, info: u8, of_ty: u64, of_body: u64) -> Ctor<F, 3> {
    with_word(6, [name, ty, body], term_data::expr_lam(of_ty, of_body)).and(info)
}

/// `Expr.forallE name type body info`.
#[inline(always)]
pub fn expr_forall<F>(name: F, ty: F, body: F, info: u8, of_ty: u64, of_body: u64) -> Ctor<F, 3> {
    with_word(7, [name, ty, body], term_data::expr_forall(of_ty, of_body)).and(info)
}

/// `Expr.letE name type value body nondep`; `of`: the words of the type, the value and the body.
#[inline(always)]
pub fn expr_let<F>(name: F, [ty, value, body]: [F; 3], nondep: bool, of: [u64; 3]) -> Ctor<F, 4> {
    let word = term_data::expr_let(of[0], of[1], of[2], nondep);
    with_word(8, [name, ty, value, body], word).and(nondep.into())
}

/// `Expr.lit literal`, of the literal's hash.
#[inline(always)]
pub fn expr_lit<F>(literal: F, of_literal: u64) -> Ctor<F, 1> {
    with_word(9, [literal], term_data::expr_lit(of_literal))
}

/// `Expr.mdata data e`.
#[inline(always)]
pub fn expr_mdata<F>(data: F, e: F, of_e: u64) -> Ctor<F, 2> {
    with_word(10, [data, e], term_data::expr_mdata(of_e))
}

/// `Expr.proj structure index e`, of the structure's name's hash, the number's and the expression's word.
#[inline(always)]
pub fn expr_proj<F>(structure: F, index: F, e: F, of: [u64; 3]) -> Ctor<F, 3> {
    let word = term_data::expr_proj(of[0], of[1], of[2]);
    with_word(11, [structure, index, e], word)
}

/// `Literal.natVal number`.
#[inline(always)]
pub fn literal_nat<F>(number: F) -> Ctor<F, 1> {
    alone(0, [number])
}

/// `Literal.strVal text`.
#[inline(always)]
pub fn literal_str<F>(text: F) -> Ctor<F, 1> {
    alone(1, [text])
}

/// `Literal.byteArrayVal bytes`.
#[inline(always)]
pub fn literal_bytes<F>(bytes: F) -> Ctor<F, 1> {
    alone(2, [bytes])
}
