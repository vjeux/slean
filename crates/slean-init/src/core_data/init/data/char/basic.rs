//! Init/Data/Char/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

/// `Char.isWhitespace c`: `c = ' ' || c = '\t' || c = '\r' || c = '\n'`.
#[lean_obj::lean_export("Char.isWhitespace", boxed)]
pub fn char_is_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    /// `Char.instInhabited`
    #[lean_obj::lean_export("Char.instInhabited", module = "Init.Data.Char.Basic")]
    pub fn c_l_char_instinhabited() -> u32 {
        65u32
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instLE", module = "Init.Data.Char.Basic")] pub c_l_char_instle "Char.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instLT", module = "Init.Data.Char.Basic")] pub c_l_char_instlt "Char.instLT" = { boxed(0) } }
}
