//! Lean's `Name` and the parts of a name, of which each form of a name is made (spec 002 FR44, FR45): Lean's object of a name that
//! stands in slean's source or that slean keeps, and the parts, the text and the kept form of an object.

use crate::init::prelude::{Name, NameApi as _, NameView, kinds};
use lean_obj::{Int, LString, Nat, Obj, Shown, Value as _};
use slean_base::names::{self, NameLit, Part};
use slean_base::number::Integer;
use std::fmt;

/// The name `lit`, made at this call.
pub fn of(lit: NameLit) -> Name {
    append(Name::anonymous(), lit)
}

/// The name `lit` under `n`.
pub fn append(n: Name, lit: NameLit) -> Name {
    lit.parts().fold(n, with)
}

/// The name that Lean prints as `text` ([`names::printed`]), as slean's attributes name declarations.
pub fn printed(text: &str) -> Name {
    names::printed(text).fold(Name::anonymous(), with)
}

/// The name `n` with one more part.
pub fn with(n: Name, part: Part<'_>) -> Name {
    match part {
        Part::Str(s) => Name::str(n, LString::new(s)),
        Part::Num(k) => Name::num(n, Nat::from_u64(k)),
        Part::Big(digits) => Name::num(n, number(digits)),
        Part::NoText(_) => Name::str(n, LString::from_bytes(part.as_bytes().unwrap_or_default())),
    }
}

/// The number of a part ([`Part::Big`]) with these `digits`.
fn number(digits: &str) -> Nat {
    let of = |digits: &str| Nat::from_decimal(digits.as_bytes()).expect("a part's digits");
    match digits.strip_prefix('-') {
        None => of(digits),
        Some(digits) => Nat::with_sign(&Integer::new(true, (&of(digits)).into())),
    }
}

/// The digits of a part that is the number `i` ([`Part::Big`]).
pub fn digits(i: &Nat) -> String {
    // (`Nat.repr` leaves the sign out)
    match i.is_below_zero() {
        true => Int::cast_ref(i.as_obj()).to_string(),
        false => i.to_string(),
    }
}

/// The name that slean keeps as `name`.
pub fn object(name: &names::Name) -> Name {
    name.parts().fold(Name::anonymous(), with)
}

/// The name `n`, for a table of slean's own.
pub fn kept(n: &Name) -> names::Name {
    parts(n, |parts| parts.iter().copied().collect())
}

/// spec 043 FR38: whether `n` has the number `first` or a higher one of the generator `_uniq`: `_uniq.557`, or `_uniq.557.1` of a task, or a name made of one.
pub fn has_number(n: &Name, first: u64) -> bool {
    let is_root =
        |n: &Name| matches!(n.view(), NameView::Str { str, .. } if str.as_bytes() == b"_uniq");
    let has = |i: &Nat| i.to_u64().is_none_or(|i| i >= first);
    ends(n).any(|n| matches!(n.view(), NameView::Num { pre, i } if has(i) && is_root(pre)))
}

/// spec 043 FR38: a text is made of `n`, or its numbers are taken out of it: where one of them is a fresh name's of the command's, that one shows.
pub fn numbers_show(n: &Name) {
    if slean_base::numbers::from().is_some_and(|first| has_number(n, first)) {
        slean_base::numbers::shows();
    }
}

/// What `f` makes of the parts of `n`, the first one first.
pub fn parts<R>(n: &Name, f: impl FnOnce(&[Part<'_>]) -> R) -> R {
    // (a part borrows the digits of a number from 2^64 on)
    let written = |n: &Name| match n.view() {
        NameView::Num { i, .. } if i.to_u64().is_none() => Some(digits(i)),
        _ => None,
    };
    let digits: Vec<String> = ends(n).filter_map(written).collect();
    let mut digits = digits.iter();
    let mut parts = Vec::new();
    for n in ends(n) {
        match n.view() {
            NameView::Str { str, .. } => parts.push(match str.is_text() {
                true => Part::Str(str.as_str()),
                false => Part::of_bytes(str.as_bytes()),
            }),
            NameView::Num { i, .. } => match i.to_u64() {
                Some(i) => parts.push(Part::Num(i)),
                None => parts.extend(digits.next().map(|digits| Part::Big(digits))),
            },
            _ => {}
        }
    }
    parts.reverse();
    f(&parts)
}

/// `n`, its prefix, that one's, and so on, to the name of its first part alone.
fn ends(n: &Name) -> impl Iterator<Item = &Name> {
    let mut next = Some(n);
    std::iter::from_fn(move || {
        let end = next?;
        next = match end.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => Some(pre),
            _ => None,
        };
        next.map(|_| end)
    })
}

/// Whether `n` is the name `lit`. No name is made for it.
pub fn is(n: &Name, lit: NameLit) -> bool {
    parts(n, |parts| lit.is(parts.iter().copied()))
}

/// Whether `n` is the name `own` that slean keeps, with the hash by which Lean finds it.
pub fn is_kept(n: &Name, own: &names::Name) -> bool {
    let mut parts = own.parts().rev();
    n.hash() == own.lean_hash()
        && ends(n).all(|n| parts.next().is_some_and(|part| last_is(n, part)))
        && parts.next().is_none()
}

/// Whether `part` is the last one of `n`.
fn last_is(n: &Name, part: Part<'_>) -> bool {
    match n.view() {
        NameView::Str { str, .. } if str.is_text() => part == Part::Str(str.as_str()),
        NameView::Str { str, .. } => part == Part::of_bytes(str.as_bytes()),
        NameView::Num { i, .. } => match i.to_u64() {
            Some(i) => part == Part::Num(i),
            None => part == Part::Big(&digits(i)),
        },
        _ => false,
    }
}

/// The last part of `n` that is a string, as it reads ([`names::last_text`]).
pub fn last_text(n: &Name) -> Option<&str> {
    ends(n).find_map(|n| match n.view() {
        NameView::Str { str, .. } => Some(str.as_str()),
        _ => None,
    })
}

/// The text of `n` without quotes, `Name.toString (escape := false)`. With them it's what [`Display`](fmt::Display) gives.
pub fn unquoted(n: &Name) -> String {
    numbers_show(n);
    parts(n, |parts| names::text(parts, false))
}

/// Lean's `Name.toString`.
impl Shown for kinds::Name {
    fn show(n: &Obj, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = Name::cast_ref(n);
        numbers_show(n);
        f.pad(&parts(n, |parts| names::text(parts, true)))
    }
}
