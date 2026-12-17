//! Init/Data/String/Modify.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::LString;

/// `String.Internal.capitalizeImpl s` (`@[export lean_string_capitalize]`, `String.capitalize`):
/// `(0 : Pos.Raw).set s ((0 : Pos.Raw).get s).toUpper`, the first character upper-cased
/// (`Char.toUpper` changes only `a`–`z`); `""` is unchanged.
#[lean_obj::lean_export("String.Internal.capitalizeImpl", symbol = "lean_string_capitalize")]
pub fn string_capitalize_impl(s: LString) -> LString {
    match s.as_bytes().first() {
        Some(&b) if b.is_ascii_lowercase() => s.set_ascii_byte(0, b.to_ascii_uppercase()),
        _ => s,
    }
}
