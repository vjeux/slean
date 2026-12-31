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
    for (_, c) in slean_rt::string::characters(&s) {
        acc = f.apply2(acc, Obj::boxed(c as usize));
    }
    LString::from_obj(acc)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Slice.instInhabitedRevByteIterator", module = "Init.Data.String.Iterate")] pub c_l_string_slice_instinhabitedrevbyteiterator "String.Slice.instInhabitedRevByteIterator" = {
        let v8035_x_1 = nat(0);
        let v8034_x_1 = nat(0);
        let v8034_x_2 = s("");
        let v8035_x_2 = ctor(0, [v8034_x_2.clone(), v8034_x_1.clone(), v8034_x_1.clone()], 0).finish();
        ctor(0, [v8035_x_2.clone(), v8035_x_1.clone()], 0).finish()
    } }
}
