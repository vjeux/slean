//! Init/Data/String/FindPos.lean (Lean 4, Apache 2.0): `String.Slice.posLE` and
//! `String.Slice.Pos.prevn` (spec 002 FR29), on the slice's bytes (a slice position is its offset).

use super::slice::bytes;
use lean_obj::{Nat, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};

/// The largest valid position at most `i` (`posLE`): a character's first byte, or the end.
fn pos_le(b: &[u8], i: usize) -> usize {
    let mut i = i.min(b.len());
    while i < b.len() && i > 0 && !slean_base::utf8::starts(b[i]) {
        i -= 1;
    }
    i
}

/// `String.Slice.posLE s offset`: the largest valid position at most `offset`.
#[lean_obj::lean_export("String.Slice.posLE", boxed)]
pub fn slice_pos_le(s: &Slice, offset: lean_types::init::prelude::PosRaw) -> SlicePos {
    let i = offset.as_obj().unbox().unwrap_or(usize::MAX);
    SlicePos::from_obj(Nat::small(pos_le(bytes(s), i)).into_obj())
}

/// `String.Slice.Pos.prevn p n`: `prev` `n` times, stopping at the start.
#[lean_obj::lean_export("String.Slice.Pos.prevn", boxed)]
pub fn slice_pos_prevn(s: &Slice, p: SlicePos, n: Nat) -> SlicePos {
    let b = bytes(s);
    let mut i = p.as_obj().unbox().unwrap_or(usize::MAX).min(b.len());
    let mut n = n.to_u64().unwrap_or(u64::MAX);
    while n > 0 && i > 0 {
        i = pos_le(b, i - 1);
        n -= 1;
    }
    SlicePos::from_obj(Nat::small(i).into_obj())
}
