//! Init/Data/String/PosRaw.lean (Lean 4, Apache 2.0): the exported `String.Pos.Raw` subtraction
//! and minimum (spec 002 FR29).

use lean_types::init::prelude::{PosRaw, PosRawApi};

/// `String.Pos.Internal.subImpl p q` (`lean_string_pos_sub`): the truncated difference.
pub fn string_pos_sub_impl(p: PosRaw, q: PosRaw) -> PosRaw {
    PosRaw::mk(p.byte_idx().sub(q.byte_idx()))
}

/// `String.Pos.Raw.Internal.minImpl p q` (`lean_string_pos_min`).
pub fn string_pos_min_impl(p: PosRaw, q: PosRaw) -> PosRaw {
    if p.byte_idx() <= q.byte_idx() { p } else { q }
}
