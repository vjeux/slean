//! Lean/Data/Array.lean: `Array.mask` and `Array.zipMasked`.

use lean_obj::{LArray, Obj};
use lean_types::{Boxed, BoxedApi};

/// `Array.mask mask xs`: the elements of `xs` where `mask` is `true` (pairs up to the shorter).
#[lean_obj::lean_export("Lean.Array.mask", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn mask(mask: &LArray<Boxed<bool>>, xs: LArray<Obj>) -> LArray<Obj> {
    let ys: Vec<Obj> = mask
        .iter()
        .zip(xs.iter())
        .filter(|(b, _)| b.get())
        .map(|(_, x)| x.clone())
        .collect();
    LArray::from_vec(ys)
}
/// `Array.zipMasked mask xs ys`: for each `mask` entry, the next element of `ys` (`true`) or of
/// `xs` (`false`). Running out skips the entry: the source's `panic!` is a `Id PUnit` do-element
/// whose result is unused, which the compiler drops (the compiled original prints nothing and
/// leaves `zs`, `i` and `j` unchanged).
#[lean_obj::lean_export("Lean.Array.zipMasked", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn zip_masked(mask: &LArray<Boxed<bool>>, xs: &LArray<Obj>, ys: &LArray<Obj>) -> LArray<Obj> {
    LArray::from_vec(zip_masked_iter(
        mask.iter().map(|b| b.get()),
        xs.iter(),
        ys.iter(),
    ))
}

/// [`zip_masked`] over iterators.
pub fn zip_masked_iter<'a, T: Clone + 'a>(
    mask: impl Iterator<Item = bool>,
    mut xs: impl Iterator<Item = &'a T>,
    mut ys: impl Iterator<Item = &'a T>,
) -> Vec<T> {
    mask.filter_map(|b| if b { ys.next() } else { xs.next() })
        .cloned()
        .collect()
}
