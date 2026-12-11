//! Orders on `Lean.Name` (Lean/Data/Name.lean), for the tree maps keyed by names
//! (`NameMap α := Std.TreeMap Name α Name.quickCmp`, `NameSet`).

use lean_types::init::prelude::{Name, NameApi, NameView};
use std::cmp::Ordering;

/// `Name.quickCmpAux`: component by component from the last one; anonymous first, numbers
/// before strings.
pub fn quick_cmp_aux(a: &Name, b: &Name) -> Ordering {
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => {
            i1.cmp(i2).then_with(|| quick_cmp_aux(p1, p2))
        }
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => s1
            .as_str()
            .cmp(s2.as_str())
            .then_with(|| quick_cmp_aux(p1, p2)),
    }
}

fn hash(n: &Name) -> u64 {
    // `Name.hash`: anonymous hashes to 1723.
    match n.obj().unbox() {
        Some(_) => 1723,
        None => n.hash(),
    }
}

/// `Name.quickCmp` (its implementation `quickCmpImpl`): the same object is equal, then by hash,
/// then `quickCmpAux`.
pub fn quick_cmp(a: &Name, b: &Name) -> Ordering {
    if a.ptr_eq(b) {
        return Ordering::Equal;
    }
    hash(a).cmp(&hash(b)).then_with(|| quick_cmp_aux(a, b))
}

/// `Name.cmp`: lexicographic from the first component; anonymous first, numbers before strings.
pub fn cmp(a: &Name, b: &Name) -> Ordering {
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => {
            cmp(p1, p2).then_with(|| i1.cmp(i2))
        }
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            cmp(p1, p2).then_with(|| s1.as_str().cmp(s2.as_str()))
        }
    }
}
