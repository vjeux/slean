//! Init/Data/Repr.lean (Lean 4, Apache 2.0): character and string literals (`Char.quote`,
//! `String.quote`), natural numbers' decimal and superscript strings (spec 002 FR29).

use crate::core_data::init::data::format::basic::{bracket, paren};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::data::repr::{Repr, ReprApi, ReprTuple, ReprTupleApi};
use lean_types::{List, ListApi, ProdApi};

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

/// `instReprTupleOfRepr`: `reprTuple a xs := repr a :: xs`.
pub fn inst_repr_tuple_of_repr(inst: Repr<Obj>) -> ReprTuple<Obj> {
    let f = Closure::from_fn_with(vec![inst.into_obj()], 2, |caps, mut args| {
        let xs = List::<Format>::from_obj(args.remove(1));
        let a = args.remove(0);
        List::cons(repr_prec_with(&caps[0], a, 0), xs).into_obj()
    });
    ReprTuple::mk(f.into_obj())
}

/// `instReprProdOfReprTuple`: `Prod.repr`, `(a, b, ...)` from the components' `reprTuple`.
pub fn inst_repr_prod_of_repr_tuple(
    inst_a: Repr<Obj>,
    inst_b: ReprTuple<Obj>,
) -> Repr<lean_types::Prod<Obj, Obj>> {
    let caps = vec![inst_a.into_obj(), inst_b.into_obj()];
    let f = Closure::from_fn_with(caps, 2, |caps, mut args| {
        let p = lean_types::Prod::<Obj, Obj>::from_obj(args.remove(0));
        let first = List::cons(repr_prec_with(&caps[0], p.fst().clone(), 0), List::nil());
        let tuple = ReprTuple::<Obj>::cast_ref(&caps[1]);
        let parts = List::<Format>::from_obj(
            Closure::cast_ref(tuple.repr_tuple()).apply2(p.snd().clone(), first.into_obj()),
        );
        let parts: Vec<Format> = parts.iter().cloned().collect();
        let sep = Format::append(Format::text(LString::new(",")), Format::line());
        let mut it = parts.into_iter().rev();
        let body = match it.next() {
            None => Format::nil(),
            Some(x) => it.fold(x, |acc, y| {
                Format::append(Format::append(acc, sep.clone()), y)
            }),
        };
        bracket(LString::new("("), body, LString::new(")")).into_obj()
    });
    Repr::mk(f.into_obj())
}
