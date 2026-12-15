//! Init/Data/String/Defs.lean (Lean 4, Apache 2.0): `String.toSlice` (spec 002 FR29).

use lean_obj::{LString, Nat, Value};
use lean_types::init::data::string::defs::{Slice, SliceApi, StringPos};

/// `String.toSlice s`: the slice of the whole string, `0` to its UTF-8 size.
pub fn string_to_slice(s: LString) -> Slice {
    let end = Nat::small(s.as_bytes().len());
    Slice::mk(
        s,
        StringPos::from_obj(Nat::small(0).into_obj()),
        StringPos::from_obj(end.into_obj()),
    )
}
