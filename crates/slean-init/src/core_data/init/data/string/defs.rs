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

/// `String.Internal.pushnImpl s c n` (`lean_string_pushn`): `c` pushed `n` times.
pub fn string_pushn_impl(s: LString, c: char, n: Nat) -> LString {
    let n = n.to_u64().unwrap_or(0) as usize;
    let mut t = s.as_str().to_string();
    t.extend(std::iter::repeat_n(c, n));
    LString::new(&t)
}

/// `String.Internal.isEmptyImpl s` (`lean_string_isempty`).
pub fn string_is_empty_impl(s: LString) -> bool {
    s.as_bytes().is_empty()
}
