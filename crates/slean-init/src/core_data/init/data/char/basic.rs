//! Init/Data/Char/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

/// `Char.isWhitespace c`: `c = ' ' || c = '\t' || c = '\r' || c = '\n'`.
#[lean_obj::lean_export("Char.isWhitespace", boxed)]
pub fn char_is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}
