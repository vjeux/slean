//! Init/Data/String/Slice.lean (Lean 4, Apache 2.0): `String.Slice.isNat`, `toNat!` and
//! `trimAscii` (spec 002 FR29), on the slice's bytes.

use crate::core_data::init::prelude::panic_message;
use lean_obj::{LString, Nat, Value};
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos};

/// The slice's text (its positions are valid by construction).
fn text(s: &Slice) -> &str {
    let b = s.start_inclusive().as_obj().unbox().unwrap_or(0);
    let e = s.end_exclusive().as_obj().unbox().unwrap_or(0);
    let all = s.str().as_str();
    &all[b.min(all.len())..e.min(all.len()).max(b.min(all.len()))]
}

/// `String.Slice.isNat s`: digits, with `_` only right after a digit, ending in a digit.
pub fn slice_is_nat(s: &Slice) -> bool {
    let mut last_was_digit = false;
    for c in text(s).chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `String.Slice.toNat! s`: the decimal number (`_` ignored), else the panic `Nat expected` and 0.
pub fn slice_to_nat_bang(s: &Slice) -> Nat {
    if !slice_is_nat(s) {
        panic_message("PANIC at String.Slice.toNat! Init.Data.String.Slice:1041:4: Nat expected");
        return Nat::small(0);
    }
    let ten = Nat::small(10);
    text(s)
        .chars()
        .fold(Nat::small(0), |n, c| match c.to_digit(10) {
            Some(d) => n.mul(&ten).add(&Nat::small(d as usize)),
            None => n,
        })
}

/// `String.Slice.trimAscii s`: without the leading and trailing `Char.isWhitespace` characters
/// (space, tab, carriage return, line feed).
pub fn slice_trim_ascii(s: Slice) -> Slice {
    let t = text(&s);
    let ws = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
    let lead = t.len() - t.trim_start_matches(ws).len();
    let trail = t.len() - t.trim_end_matches(ws).len();
    let b = s.start_inclusive().as_obj().unbox().unwrap_or(0);
    let (nb, ne) = if lead == t.len() {
        (b + lead, b + lead)
    } else {
        (b + lead, b + t.len() - trail)
    };
    let pos = |i: usize| StringPos::from_obj(Nat::small(i).into_obj());
    Slice::mk(
        LString::cast_ref(s.str().as_obj()).clone(),
        pos(nb),
        pos(ne),
    )
}
