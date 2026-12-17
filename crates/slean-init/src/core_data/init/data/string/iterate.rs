//! Init/Data/String/Iterate.lean (Lean 4, Apache 2.0): the exported `String.Internal.foldlImpl`
//! (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};

/// `String.Internal.foldlImpl f init s` (`lean_string_foldl`): `f` over the characters, left to
/// right.
#[lean_obj::lean_export("String.Internal.foldlImpl", symbol = "lean_string_foldl")]
pub fn string_foldl_impl(f: Obj, init: LString, s: LString) -> LString {
    let f = Closure::cast_ref(&f);
    let mut acc = init.into_obj();
    for c in s.as_str().chars() {
        acc = f.apply2(acc, Obj::boxed(c as usize));
    }
    LString::from_obj(acc)
}
