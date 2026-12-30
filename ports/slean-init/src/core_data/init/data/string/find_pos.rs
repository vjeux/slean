//! Init/Data/String/FindPos.lean (Lean 4, Apache 2.0): `String.Slice.posLE` and
//! `String.Slice.Pos.prevn` (spec 002 FR29), on the slice's bytes (a slice position is its offset).

use super::slice::bytes;
use lean_obj::{Nat, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::prelude::{PosRaw, PosRawApi as _};

/// The largest valid position at most `i` (`posLE`), which is in `b` or its end: a character's first byte, or the end.
fn pos_le(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && i > 0 && !slean_base::utf8::starts(b[i]) {
        i -= 1;
    }
    i
}

/// `String.Slice.posLE s offset`: the largest valid position at most `offset`.
#[lean_obj::lean_export("String.Slice.posLE", boxed)]
#[inline(always)]
pub fn slice_pos_le(s: &Slice, offset: PosRaw) -> SlicePos {
    let b = bytes(s);
    let i = offset.byte_idx().cut().min(b.len());
    SlicePos::from_obj(Nat::small(pos_le(b, i)).into_obj())
}

/// `String.Slice.Pos.prevn p n`: `prev` `n` times, stopping at the start.
#[lean_obj::lean_export("String.Slice.Pos.prevn", boxed)]
pub fn slice_pos_prevn(s: &Slice, p: SlicePos, n: Nat) -> SlicePos {
    let b = bytes(s);
    let mut i = Nat::cast_ref(p.as_obj()).cut().min(b.len());
    for () in n.cut().times() {
        let Some(before) = i.checked_sub(1) else {
            break;
        };
        i = pos_le(b, before);
    }
    SlicePos::from_obj(Nat::small(i).into_obj())
}
