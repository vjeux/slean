//! Init/Data/Ord/Array.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Array.compareLex`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};

/// `Array.compareLex.go cmp a₁ a₂ i` (`_redArg`, the arrays borrowed): `a₁[i:]` and `a₂[i:]`
/// compared lexicographically by `cmp`, a missing element first (`Ordering`: `lt` 0, `eq` 1,
/// `gt` 2).
#[lean_obj::lean_export("Array.compareLex.go._redArg", boxed)]
pub fn array_compare_lex_go_red_arg(cmp: Obj, a1: &Obj, a2: &Obj, i: Obj) -> u8 {
    let (a1, a2) = (LArray::<Obj>::cast_ref(a1), LArray::<Obj>::cast_ref(a2));
    let cmp = Closure::from_obj(cmp);
    let mut i = Nat::from_obj(i).cut().min(a1.len().max(a2.len()));
    loop {
        match (a1.get(i), a2.get(i)) {
            (None, None) => return 1,
            (None, Some(_)) => return 0,
            (Some(_), None) => return 2,
            (Some(x), Some(y)) => match cmp.clone().into_apply2(x.clone(), y.clone()).unbox() {
                Some(0) => return 0,
                Some(1) => i += 1,
                _ => return 2,
            },
        }
    }
}
