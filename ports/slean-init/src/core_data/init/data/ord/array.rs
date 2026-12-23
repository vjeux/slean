//! Init/Data/Ord/Array.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Array.compareLex`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};

/// `Array.compareLex cmp a₁ a₂` (`go 0`, its `go` compiled into it; the arrays borrowed): `a₁`
/// and `a₂` compared lexicographically by `cmp`, a missing element first (`Ordering`: `lt` 0, `eq`
/// 1, `gt` 2).
#[lean_obj::lean_export("Array.compareLex", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed, ret_repr = u8)]
pub fn array_compare_lex(cmp: Obj, a1: &Obj, a2: &Obj) -> u8 {
    let (a1, a2) = (LArray::<Obj>::cast_ref(a1), LArray::<Obj>::cast_ref(a2));
    let cmp = Closure::from_obj(cmp);
    let mut i = 0usize;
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
