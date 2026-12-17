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
    let (mut i, mut j) = (0, 0);
    let mut zs = Vec::with_capacity(mask.len());
    for b in mask.iter() {
        if b.get() {
            if let Some(z) = ys.get(j) {
                zs.push(z.clone());
                j += 1;
            }
        } else if let Some(z) = xs.get(i) {
            zs.push(z.clone());
            i += 1;
        }
    }
    LArray::from_vec(zs)
}
