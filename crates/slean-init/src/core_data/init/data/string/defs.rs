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

// ---- The compiled lambdas of the `String.Pos.Raw`/`Slice` arithmetic instances
// (Init/Data/String/Defs.lean), untyped as compiled lambdas are: a raw position is its byte index
// (a `Nat`), a slice's size is `endExclusive - startInclusive`. ----

/// A slice's `utf8ByteSize`.
fn slice_size(s: &lean_obj::Obj) -> Nat {
    let s = Slice::cast_ref(s);
    let start = Nat::cast_ref(s.start_inclusive().as_obj());
    let end = Nat::cast_ref(s.end_exclusive().as_obj());
    end.sub(start)
}

/// `String.instHAddRawSlice`'s `p + s` (`_lam_0`): `⟨p.byteIdx + s.utf8ByteSize⟩`.
pub fn inst_hadd_raw_slice_lam(p: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    Nat::cast_ref(p).add(&slice_size(s)).into_obj()
}

/// `String.instHAddSliceRaw`'s `s + p` (`_lam_0`): `⟨s.utf8ByteSize + p.byteIdx⟩`.
pub fn inst_hadd_slice_raw_lam(s: &lean_obj::Obj, p: &lean_obj::Obj) -> lean_obj::Obj {
    slice_size(s).add(Nat::cast_ref(p)).into_obj()
}

/// `String.instHSubRawSlice`'s `p - s` (`_lam_0`): `⟨p.byteIdx - s.utf8ByteSize⟩`.
pub fn inst_hsub_raw_slice_lam(p: &lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    Nat::cast_ref(p).sub(&slice_size(s)).into_obj()
}
