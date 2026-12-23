//! Lean's `Name` of a name that stands in slean's source (spec 002 FR44).

use crate::init::prelude::{Name, NameApi as _};
use lean_obj::{LString, Nat};
use slean_base::names::{self, NameLit, Part};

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
        Part::Big(digits) => Name::num(
            n,
            Nat::from_decimal(digits.as_bytes()).expect("a part's digits"),
        ),
    }
}
