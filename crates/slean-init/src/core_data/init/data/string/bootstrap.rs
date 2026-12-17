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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{nat, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instInhabited", module = "Init.Data.String.Bootstrap")] pub c_l_string_instinhabited "String.instInhabited" = { s("") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instOfNatRaw", module = "Init.Data.String.Bootstrap")] pub c_l_string_instofnatraw "String.instOfNatRaw" = { nat(0) } }
}
