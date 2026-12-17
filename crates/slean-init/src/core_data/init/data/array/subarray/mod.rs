//! Init/Data/Array/Subarray.lean (Lean 4, Apache 2.0) (spec 002 FR29). A `Subarray` (a
//! one-field `Std.Slice` of `Std.Slice.Internal.SubarrayData`) is its `SubarrayData`:
//! constructor 0 with `array`, `start` and `stop`.

pub mod split;

use lean_obj::{LArray, Nat, Obj, Value};

/// A subarray's `array`, `start` and `stop`, borrowed.
pub(crate) fn parts(s: &Obj) -> (&Obj, usize, usize) {
    let c = s
        .ctor()
        .filter(|c| c.tag() == 0 && c.has_shape(3, 0))
        .unwrap_or_else(|| panic!("Subarray: not a subarray: {s:?}"));
    let idx = |o: &Obj| Nat::cast_ref(o).to_small().expect("a subarray bound");
    (c.field(0), idx(c.field(1)), idx(c.field(2)))
}

/// `Subarray.get s i` (`_redArg`, both borrowed): `s.array[s.start + i]`.
#[lean_obj::lean_export("Subarray.get._redArg", boxed)]
pub fn subarray_get_red_arg(s: &Obj, i: &Obj) -> Obj {
    let (array, start, _) = parts(s);
    let i = Nat::cast_ref(i).to_small().unwrap_or(usize::MAX);
    LArray::<Obj>::cast_ref(array)
        .get(start.saturating_add(i))
        .unwrap_or_else(|| panic!("Subarray.get: index {i} out of bounds"))
        .clone()
}

/// `Array.toSubarray as start stop` (`_redArg`): `as[start:stop]`, `stop` clamped to the size and
/// `start` to `stop`.
#[lean_obj::lean_export("Array.toSubarray._redArg")]
pub fn array_to_subarray_red_arg(xs: Obj, start: Obj, stop: Obj) -> Obj {
    let size = LArray::<Obj>::cast_ref(&xs).len();
    let n = |o: Obj| Nat::from_obj(o).to_small().unwrap_or(usize::MAX);
    let stop = n(stop).min(size);
    let start = n(start).min(stop);
    Obj::new_ctor(
        0,
        [
            xs,
            Nat::small(start).into_obj(),
            Nat::small(stop).into_obj(),
        ],
        0,
    )
    .finish()
}
