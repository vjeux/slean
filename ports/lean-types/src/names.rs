//! Lean's `Name` and the parts of a name, of which each form of a name is made (spec 002 FR44, FR45): Lean's object of a name that
//! stands in slean's source or that slean keeps, and the parts, the text and the kept form of an object.

use crate::computed;
use crate::init::prelude::{Name, NameApi as _, NameView, kinds};
use lean_obj::{LString, Nat, Obj, Shown, Value as _};
use slean_base::hash::{mix_hash, string_hash};
use slean_base::names::{self, NameLit, Number, Part};
use slean_base::number::NatForm;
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
        Part::Big(text) => Name::num(n, number(text)),
        Part::NoText(_) => Name::str(n, LString::from_bytes(part.as_bytes().unwrap_or_default())),
    }
}

/// The number with this text ([`Part::Big`]).
fn number(text: &str) -> Nat {
    let (below_zero, limbs) = names::object_of(text);
    Nat::object_with(below_zero, &limbs)
}

/// The part that the number `i` is, by itself.
pub fn number_of(i: &Nat) -> Number {
    match i.parts() {
        // (a scalar: the number itself)
        None => Number::Word(i.low_u64()),
        Some((below_zero, limbs)) => Number::of_object(below_zero, limbs),
    }
}

/// The number `i` where it's one below 2^64 that Lean has so itself: an object that says another number's digits is none ([`NatForm`]).
pub fn word(i: &Nat) -> Option<u64> {
    i.to_u64().filter(|_| i.form() == NatForm::Leans)
}

/// The prefix and the number of `n` where that's the name that Lean makes of the two, `Name.num prefix number`: nobody else has these two, so they can stand for it. `None` for any other name.
pub fn numbered(n: &Name) -> Option<(&Name, u64)> {
    match n.view() {
        NameView::Num { pre, i } if is_as_made(n) => Some((pre, word(i)?)),
        _ => None,
    }
}

/// Whether `n` holds the hash that Lean gives the name which it makes of the prefix and the last part of `n`.
pub fn is_as_made(n: &Name) -> bool {
    let (pre, last) = match n.view() {
        NameView::Str { pre, str } => (pre, string_hash(str.as_bytes())),
        NameView::Num { pre, i } => (pre, computed::number_hash(i)),
        _ => return true,
    };
    n.hash() == mix_hash(pre.hash(), last)
}

/// The name that slean keeps as `name`.
pub fn object(name: &names::Name) -> Name {
    holding(name.parts().fold(Name::anonymous(), with), name.lean_hash())
}

/// The name `n` as an object that holds the hash `hash` ([`names::Name::holding`]), as `n` itself does as a rule.
pub fn holding(n: Name, hash: u64) -> Name {
    let (tag, pre, last) = match n.view() {
        _ if n.hash() == hash => return n,
        NameView::Str { pre, str } => (1, pre, str.as_obj()),
        NameView::Num { pre, i } => (2, pre, i.as_obj()),
        _ => return n,
    };
    let fields = [pre.as_obj().clone(), last.clone()];
    Name::from_obj(Obj::new_ctor(tag, fields, 8).u64(0, hash).finish())
}

/// The name `n`, for a table of slean's own.
pub fn kept(n: &Name) -> names::Name {
    let of_parts: names::Name = parts(n, |parts| parts.iter().copied().collect());
    of_parts.holding(n.hash())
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
    // (a part borrows the text of a number that isn't one of Lean's below 2^64)
    let written = |n: &Name| match n.view() {
        NameView::Num { i, .. } if word(i).is_none() => Some(number_of(i)),
        _ => None,
    };
    let written: Vec<Number> = ends(n).filter_map(written).collect();
    let mut written = written.iter();
    let mut parts = Vec::new();
    for n in ends(n) {
        match n.view() {
            NameView::Str { str, .. } => parts.push(match str.is_text() {
                true => Part::Str(str.as_str()),
                false => Part::of_bytes(str.as_bytes()),
            }),
            NameView::Num { i, .. } => match word(i) {
                Some(i) => parts.push(Part::Num(i)),
                None => parts.extend(written.next().map(Number::part)),
            },
            _ => {}
        }
    }
    parts.reverse();
    f(&parts)
}

/// Whether the object `n`, whose parts are `parts`, holds the hash that they make: one that holds another hash is another name to Lean. (What each of its prefixes holds doesn't count.)
pub fn has_its_hash(n: &Name, parts: &[Part<'_>]) -> bool {
    n.hash() == (parts.iter().copied()).fold(names::ANONYMOUS_HASH, names::hash)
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

/// Whether `n` is the name `lit`: with its parts, and with the hash by which Lean finds it. No name is made for it.
pub fn is(n: &Name, lit: NameLit) -> bool {
    parts(n, |parts| lit.is(parts.iter().copied())) && n.hash() == lit.lean_hash()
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
        NameView::Num { i, .. } => part == number_of(i).part(),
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
