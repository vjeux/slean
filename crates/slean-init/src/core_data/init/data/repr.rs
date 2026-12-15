//! Init/Data/Repr.lean (Lean 4, Apache 2.0): character and string literals (`Char.quote`,
//! `String.quote`), natural numbers' decimal and superscript strings (spec 002 FR29).

use crate::core_data::init::data::format::basic::paren;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::data::repr::{Repr, ReprApi};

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
