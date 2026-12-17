//! Init/Data/Array/Subarray/Split.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use super::parts;
use lean_obj::{Nat, Obj, Value};

/// `Subarray.drop arr i` (`_redArg`, `i` borrowed): the subarray without its first `i` elements,
/// `start := min (arr.start + i) arr.stop`.
#[lean_obj::lean_export("Subarray.drop._redArg", boxed)]
pub fn subarray_drop_red_arg(s: Obj, i: &Obj) -> Obj {
    let (array, start, stop) = parts(&s);
    let i = Nat::cast_ref(i).to_small().unwrap_or(usize::MAX);
    let start = start.saturating_add(i).min(stop);
    let array = array.clone();
    Obj::new_ctor(
        0,
        [
            array,
            Nat::small(start).into_obj(),
            Nat::small(stop).into_obj(),
        ],
        0,
    )
    .finish()
}
