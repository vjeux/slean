//! Lean/Data/Array.lean: `Array.mask` and `Array.zipMasked`.

use lean_obj::{LArray, Obj};
use lean_types::{Boxed, BoxedApi};

/// `Array.mask mask xs`: the elements of `xs` where `mask` is `true` (pairs up to the shorter).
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
/// `xs` (`false`); running out panics as the original does.
pub fn zip_masked(mask: &LArray<Boxed<bool>>, xs: &LArray<Obj>, ys: &LArray<Obj>) -> LArray<Obj> {
    let (mut i, mut j) = (0, 0);
    let mut zs = Vec::with_capacity(mask.len());
    for b in mask.iter() {
        let next = if b.get() {
            j += 1;
            ys.get(j - 1)
        } else {
            i += 1;
            xs.get(i - 1)
        };
        match next {
            Some(z) => zs.push(z.clone()),
            None => {
                return crate::exports::lean_data_array::originals::zip_masked(mask, xs, ys);
            }
        }
    }
    LArray::from_vec(zs)
}
