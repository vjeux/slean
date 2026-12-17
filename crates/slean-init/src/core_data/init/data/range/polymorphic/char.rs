//! Init/Data/Range/Polymorphic/Char.lean (Lean 4, Apache 2.0) (spec 002 FR28): the sizes of
//! character ranges, by `Char.ordinal` (the surrogates skipped).

use crate::core_data::init::data::char::ordinal::{NUM_CODE_POINTS, ordinal};
use lean_obj::{Nat, Obj, Value};

/// A closed range's size (`instHasSize`, `_lam_0`): `hi.ordinal + 1 - lo.ordinal`.
#[lean_obj::lean_export("Char.instHasSize._lam_0", boxed)]
pub fn char_has_size_lam(lo: u32, hi: u32) -> Obj {
    Nat::small((ordinal(hi) as usize + 1).saturating_sub(ordinal(lo) as usize)).into_obj()
}

/// A half-open range's size (`instHasSize_1`, `_lam_0`): `hi.ordinal + 1 - lo.ordinal - 1`.
#[lean_obj::lean_export("Char.instHasSize_1._lam_0", boxed)]
pub fn char_has_size_1_lam(lo: u32, hi: u32) -> Obj {
    let s = (ordinal(hi) as usize + 1).saturating_sub(ordinal(lo) as usize);
    Nat::small(s.saturating_sub(1)).into_obj()
}

/// An unbounded range's size from `hi` (`instHasSize_2`, `_lam_0`): `numCodePoints - hi.ordinal`.
#[lean_obj::lean_export("Char.instHasSize_2._lam_0", boxed)]
pub fn char_has_size_2_lam(hi: u32) -> Obj {
    Nat::small((NUM_CODE_POINTS as usize).saturating_sub(ordinal(hi) as usize)).into_obj()
}
