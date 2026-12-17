//! Init/Data/Array/QSort/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Array.qsort`, the
//! in-place quicksort, as its compiled generic form runs it (`lt` a closure).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};

/// `lt a b` of an `α → α → Bool` closure.
fn lt(f: &Closure, a: &Obj, b: &Obj) -> bool {
    f.apply2(a.clone(), b.clone()).unbox() == Some(1)
}

/// `qpartition as lt lo hi` (`lo < hi`): the median of `as[lo]`, `as[mid]` and `as[hi]` swapped
/// to `hi` as the pivot, then every element of `as[lo:hi]` less than it swapped down in turn and
/// the pivot swapped to the end of those; the pivot's index.
fn qpartition(f: &Closure, xs: &mut [Obj], lo: usize, hi: usize) -> usize {
    let mid = (lo + hi) / 2;
    if lt(f, &xs[mid], &xs[lo]) {
        xs.swap(lo, mid);
    }
    if lt(f, &xs[hi], &xs[lo]) {
        xs.swap(lo, hi);
    }
    if lt(f, &xs[mid], &xs[hi]) {
        xs.swap(mid, hi);
    }
    let pivot = xs[hi].clone();
    let mut i = lo;
    for k in lo..hi {
        if lt(f, &xs[k], &pivot) {
            xs.swap(i, k);
            i += 1;
        }
    }
    xs.swap(i, hi);
    i
}

/// `qsort.sort as lo hi`: `as[lo..=hi]` sorted; the outer recursive call
/// (`sort (sort as lo mid) (mid+1) hi`) is a tail call, so a loop.
fn sort(f: &Closure, xs: &mut [Obj], mut lo: usize, hi: usize) {
    while lo < hi {
        let mid = qpartition(f, xs, lo, hi);
        if mid >= hi {
            return;
        }
        sort(f, xs, lo, mid);
        lo = mid + 1;
    }
}

/// `Array.qsort as lt lo hi` (`_redArg`): `as[lo..=hi]` sorted by `lt`, in place when `as` is
/// exclusive (else on a copy, as `Array.swap` does), the bounds clamped to the array
/// (`lo := min lo (as.size - 1)`, `hi := max lo (min hi (as.size - 1))`).
#[lean_obj::lean_export("Array.qsort._redArg")]
pub fn array_qsort_red_arg(xs: Obj, lt: Obj, lo: Obj, hi: Obj) -> Obj {
    let mut xs = LArray::<Obj>::from_obj(xs);
    let n = xs.len();
    if n == 0 {
        return xs.into_obj();
    }
    let small = |o: Obj| Nat::from_obj(o).to_small().unwrap_or(usize::MAX);
    let lo = small(lo).min(n - 1);
    let hi = lo.max(small(hi).min(n - 1));
    if lo < hi {
        let f = Closure::from_obj(lt);
        sort(&f, xs.make_mut().as_mut_slice(), lo, hi);
    }
    xs.into_obj()
}
