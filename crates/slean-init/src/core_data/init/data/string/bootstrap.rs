//! Init/Data/String/Bootstrap.lean (Lean 4, Apache 2.0): `List.asString` (spec 002 FR29).

use lean_obj::LString;
use lean_types::{Boxed, BoxedApi, List, ListApi};

/// `List.asString l`: `String.ofList l`, the string of the characters.
#[lean_obj::lean_export("List.asString")]
pub fn list_as_string(l: List<Boxed<u32>>) -> LString {
    let s: String = l
        .iter()
        .map(|c| char::from_u32(c.get()).unwrap_or('\u{0}'))
        .collect();
    LString::new(&s)
}
