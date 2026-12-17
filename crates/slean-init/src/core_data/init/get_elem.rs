//! Init/GetElem.lean (Lean 4, Apache 2.0): `List.get?Internal` (spec 002 FR29).

use lean_obj::{Nat, Obj, Value};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

/// `List.get?Internal as i`: the element at `i`, `none` past the end.
#[lean_obj::lean_export("List.get?Internal", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn list_get_q_internal(as_: &List<Obj>, i: Nat) -> lean_types::Option<Obj> {
    // A position beyond `u64` is beyond the end of every list.
    let found = i
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .and_then(|i| as_.iter().nth(i));
    match found {
        Some(a) => lean_types::Option::some(a.clone()),
        None => lean_types::Option::none(),
    }
}

/// `Syntax.instGetElemNatTrue`'s `getElem stx i _` (`_lam_0`): `stx.getArg i`.
#[lean_obj::lean_export("Lean.Syntax.instGetElemNatTrue._lam_0", erased = [2], boxed)]
pub fn syntax_get_elem_lam(stx: &Obj, i: &Obj) -> Obj {
    use lean_types::init::prelude::Syntax;
    crate::core_data::init::prelude::syntax_get_arg(Syntax::cast_ref(stx), Nat::cast_ref(i))
        .into_obj()
}

/// `outOfBounds` (`_redArg`, over the `Inhabited` instance): `panic! "index out of bounds"`.
#[lean_obj::lean_export("outOfBounds._redArg", boxed)]
pub fn out_of_bounds_red_arg(inst: &Obj) -> Obj {
    lean_obj::lean_h::panic_fn_borrowed(
        inst,
        lean_obj::LString::new("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    )
}

/// `List.get!Internal as i` (`_redArg`, over the `Inhabited` instance): `as[i]`, or
/// `panic! "invalid index"`.
#[lean_obj::lean_export("List.get!Internal._redArg", boxed)]
pub fn list_get_bang_internal_red_arg(inst: &Obj, xs: &Obj, i: Obj) -> Obj {
    let i = Nat::from_obj(i).to_small().unwrap_or(usize::MAX);
    match List::<Obj>::cast_ref(xs).iter().nth(i) {
        Some(a) => a.clone(),
        None => lean_obj::lean_h::panic_fn_borrowed(
            inst,
            lean_obj::LString::new("PANIC at List.get!Internal Init.GetElem:333:18: invalid index"),
        ),
    }
}
