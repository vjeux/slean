//! Init/Data/Repr.lean (Lean 4, Apache 2.0): character and string literals (`Char.quote`,
//! `String.quote`), natural numbers' decimal and superscript strings (spec 002 FR29).

use crate::core_data::init::data::format::basic::paren;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::data::repr::{Repr, ReprApi};
use lean_types::{BoxedApi as _, ListApi as _};

/// `Nat.digitChar n`: `0`-`9`, `a`-`f`, else `*`.
fn digit_char(n: u32) -> char {
    char::from_digit(n, 16).unwrap_or('*')
}

/// `Char.quoteCore c inString`: `c` escaped as in a character (or, with `inString`, string)
/// literal.
fn quote_core(c: char, in_string: bool, out: &mut String) {
    match c {
        '\n' => out.push_str("\\n"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        '\'' if !in_string => out.push_str("\\'"),
        _ if (c as u32) <= 31 || c == '\x7f' => {
            let n = c as u32;
            out.push_str("\\x");
            out.push(digit_char(n / 16));
            out.push(digit_char(n % 16));
        }
        _ => out.push(c),
    }
}

/// `Char.quote c`: `c` as a character literal.
pub fn char_quote(c: char) -> LString {
    let mut s = String::from("'");
    quote_core(c, false, &mut s);
    s.push('\'');
    LString::new(&s)
}

/// `String.quote s`: `s` as a string literal.
pub fn string_quote(s: LString) -> LString {
    let mut out = String::from("\"");
    for c in s.as_str().chars() {
        quote_core(c, true, &mut out);
    }
    out.push('"');
    LString::new(&out)
}

/// `Nat.reprFast n`: the decimal digits of `n`.
pub fn nat_repr_fast(n: Nat) -> LString {
    LString::new(&n.to_string())
}

/// `Nat.toSuperscriptString n`: the decimal digits of `n` as Unicode superscripts.
pub fn nat_to_superscript_string(n: Nat) -> LString {
    const SUPER: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    let s: String = n
        .to_string()
        .chars()
        .map(|d| SUPER[d.to_digit(10).unwrap_or(0) as usize])
        .collect();
    LString::new(&s)
}

// ----- Repr instances -----

/// `max_prec`.
const MAX_PREC: u64 = 1024;

/// `Repr.addAppParen f prec`: `f` in parentheses at application precedence.
pub fn repr_add_app_paren(f: Format, prec: &Nat) -> Format {
    if prec.to_u64().is_none_or(|p| p >= MAX_PREC) {
        paren(f)
    } else {
        f
    }
}

/// `reprPrec a prec` with the instance `inst`.
fn repr_prec_with(inst: &Obj, a: Obj, prec: u64) -> Format {
    let inst = Repr::<Obj>::cast_ref(inst);
    Format::from_obj(Closure::cast_ref(inst.repr_prec()).apply2(a, Nat::from_u64(prec).into_obj()))
}

/// `repr a`: `reprPrec a 0`.
pub fn repr(inst: Repr<Obj>, a: Obj) -> Format {
    repr_prec_with(inst.as_obj(), a, 0)
}

// ----- Compiled lambdas of Init.Data.Repr's instances (untyped, as compiled lambdas are) -----

/// `Format.text s` as an object.
fn text(s: LString) -> lean_obj::Obj {
    Format::text(s).into_obj()
}

/// `instReprChar`'s `reprPrec c _` (`_lam_0`): `Char.quote c`.
pub fn inst_repr_char_lam(c: u32, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(char_quote(char::from_u32(c).unwrap_or('\u{0}')))
}

/// `instReprEmpty`'s `reprPrec` (`_lam_0`): unreachable, `Empty` having no values.
pub fn inst_repr_empty_lam(_x: u8, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    unreachable!("instReprEmpty: unreachable code has been reached")
}

/// `instReprPUnit`'s `reprPrec` (`_lam_0`): `PUnit.unit`.
pub fn inst_repr_punit_lam(_x: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(LString::new("PUnit.unit"))
}

/// `instReprUnit`'s `reprPrec` (`_lam_0`): `()`.
pub fn inst_repr_unit_lam(_x: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(LString::new("()"))
}

/// `instReprRaw` (`String.Pos.Raw`)'s `reprPrec p _` (`_lam_0`): `{ byteIdx := n }`.
pub fn inst_repr_pos_raw_lam(n: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    let f = Format::append(
        Format::append(
            Format::text(LString::new("{ byteIdx := ")),
            Format::text(nat_repr_fast(Nat::from_obj(n))),
        ),
        Format::text(LString::new(" }")),
    );
    f.into_obj()
}

/// `instReprRaw_1` (`Substring.Raw`)'s `reprPrec s _` (`_lam_0`): `"<s>".toRawSubstring`.
pub fn inst_repr_substring_raw_lam(ss: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::{PosRawApi, SubstringRaw, SubstringRawApi};
    let ss = SubstringRaw::from_obj(ss);
    let bytes = ss.str().as_bytes();
    let b = ss
        .start_pos()
        .byte_idx()
        .to_small()
        .unwrap_or(0)
        .min(bytes.len());
    let e = ss
        .stop_pos()
        .byte_idx()
        .to_small()
        .unwrap_or(0)
        .clamp(b, bytes.len());
    let s = LString::new(&String::from_utf8_lossy(&bytes[b..e]));
    let q = string_quote(s);
    text(LString::new(&format!("{}.toRawSubstring", q.as_str())))
}

/// `instReprString`'s `reprPrec s _` (`_lam_0`): `String.quote s`.
pub fn inst_repr_string_lam(s: lean_obj::Obj, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(string_quote(LString::from_obj(s)))
}

/// `instReprUInt8`'s `reprPrec` (`_lam_0`): the decimal digits.
pub fn inst_repr_uint8_lam(x: u8, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(Nat::from_u64(x as u64)))
}

/// `instReprUInt16`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_uint16_lam(x: u16, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(Nat::from_u64(x as u64)))
}

/// `instReprUInt32`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_uint32_lam(x: u32, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(Nat::from_u64(x as u64)))
}

/// `instReprUInt64`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_uint64_lam(x: u64, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(Nat::from_u64(x)))
}

/// `instReprUSize`'s `reprPrec` (`_lam_0`).
pub fn inst_repr_usize_lam(x: usize, _prec: &lean_obj::Obj) -> lean_obj::Obj {
    text(nat_repr_fast(Nat::from_u64(x as u64)))
}

/// `Char.quoteCore c inString`: `c` escaped as in a character literal (in a string literal with
/// `inString`, where `'` stays).
pub fn char_quote_core(c: char, in_string: bool) -> LString {
    let mut out = String::new();
    quote_core(c, in_string, &mut out);
    LString::new(&out)
}

/// `Nat.superDigitChar n`: the superscript digit of `n < 10`, else `*`.
pub fn nat_super_digit_char(n: &Nat) -> char {
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    n.to_u64()
        .and_then(|d| DIGITS.get(d as usize).copied())
        .unwrap_or('*')
}

/// `Nat.toSuperDigitsAux n ds`: `n`'s superscript digits before `ds`.
pub fn nat_to_super_digits_aux(
    n: Nat,
    ds: lean_types::List<lean_types::Boxed<u32>>,
) -> lean_types::List<lean_types::Boxed<u32>> {
    let mut acc = ds;
    let mut n = n;
    let ten = Nat::small(10);
    loop {
        let d = nat_super_digit_char(&n.modulo(&ten));
        acc = lean_types::List::cons(lean_types::Boxed::new(d as u32), acc);
        n = n.div(&ten);
        if n.is_zero() {
            return acc;
        }
    }
}

/// `reprStr a`: `reprPrec a 0` rendered at the default width.
pub fn repr_str(inst: Repr<Obj>, a: Obj) -> LString {
    let f = repr_prec_with(inst.as_obj(), a, 0);
    let w = crate::core_data::init::data::format::basic::def_width();
    crate::core_data::init::data::format::basic::pretty(f, &w, Nat::small(0), Nat::small(0))
}
