//! Init/Data/Char/Ordinal.lean (Lean 4, Apache 2.0) (spec 002 FR28): the bijection between `Char`
//! and `Fin Char.numCodePoints` (code points above the surrogates shifted down by their number)
//! and the successors it defines.

use lean_types::{Boxed, BoxedApi as _, Option as LOption, OptionApi as _};

/// `Char.numSurrogates`.
const NUM_SURROGATES: u32 = 2048;
/// `Char.numCodePoints`.
pub(crate) const NUM_CODE_POINTS: u32 = 1112064;

/// `Char.ordinal c`: `c.val` below the surrogates, `c.val - numSurrogates` above them.
pub(crate) fn ordinal(c: u32) -> u32 {
    if c < 0xd800 { c } else { c - NUM_SURROGATES }
}

/// `Char.ofOrdinal f`: `ordinal`'s inverse.
fn of_ordinal(f: u32) -> u32 {
    if f < 0xd800 { f } else { f + NUM_SURROGATES }
}

/// `Char.succ? c`: the next character, skipping the surrogates; `none` after `0x10ffff`.
#[lean_obj::lean_export("Char.succ?", boxed)]
pub fn char_succ_q(c: char) -> LOption<Boxed<u32>> {
    let v = c as u32;
    if v < 0xd7ff {
        LOption::some(Boxed::new(v + 1))
    } else if v == 0xd7ff {
        LOption::some(Boxed::new(0xe000))
    } else if v < 0x10ffff {
        LOption::some(Boxed::new(v + 1))
    } else {
        LOption::none()
    }
}

/// `Char.succMany? m c`: `c.ordinal.addNat? m |>.map Char.ofOrdinal`, the `m`-th next character.
#[lean_obj::lean_export("Char.succMany?", boxed)]
pub fn char_succ_many_q(m: &lean_obj::Nat, c: char) -> LOption<Boxed<u32>> {
    let o = ordinal(c as u32) as u64;
    match m.to_u64().and_then(|m| m.checked_add(o)) {
        Some(n) if n < NUM_CODE_POINTS as u64 => LOption::some(Boxed::new(of_ordinal(n as u32))),
        _ => LOption::none(),
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat};
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.numCodePoints", module = "Init.Data.Char.Ordinal")] pub c_l_char_numcodepoints "Char.numCodePoints" = { nat(1112064) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.numSurrogates", module = "Init.Data.Char.Ordinal")] pub c_l_char_numsurrogates "Char.numSurrogates" = { nat(2048) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.succ?._closed_0._boxed_const_1", module = "Init.Data.Char.Ordinal")] pub c_l_char_succ_x3f_closed_0_boxed_const_1 "Char.succ?._closed_0._boxed_const_1" = { let x_1 = 57344u32; boxed(x_1 as usize) } }
}
