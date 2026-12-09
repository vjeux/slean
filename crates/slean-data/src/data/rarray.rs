//! Lean/Data/RArray.lean: building a balanced `RArray` from a function or an array (`ofFn`,
//! `ofArray`). `RArray.toExpr` stays Lean's (MetaM).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::r_array::{RArray, RArrayApi};

/// `RArray.ofFn.go f lb ub`: a leaf when `lb + 1 = ub`, else split at the midpoint.
fn go(leaf: &dyn Fn(usize) -> Obj, lb: usize, ub: usize) -> RArray<Obj> {
    if lb + 1 == ub {
        RArray::leaf(leaf(lb))
    } else {
        let mid = (lb + ub) / 2;
        RArray::branch(Nat::small(mid), go(leaf, lb, mid), go(leaf, mid, ub))
    }
}
/// `RArray.ofFn f h` (`0 < n`).
pub fn of_fn(n: &Nat, f: Obj) -> RArray<Obj> {
    let f = Closure::from_obj(f);
    match n.to_u64() {
        Some(n) if n > 0 => go(&|i| f.apply1(Nat::small(i).into_obj()), 0, n as usize),
        _ => crate::exports::lean_data_rarray::originals::of_fn(n, f.into_obj()),
    }
}
/// `RArray.ofArray xs h` (`0 < xs.size`).
pub fn of_array(xs: LArray<Obj>) -> RArray<Obj> {
    if xs.is_empty() {
        return crate::exports::lean_data_rarray::originals::of_array(xs.clone());
    }
    go(&|i| xs.get(i).cloned().expect("in bounds"), 0, xs.len())
}
