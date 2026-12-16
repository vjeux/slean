//! Init/GetElem.lean (Lean 4, Apache 2.0): `List.get?Internal` (spec 002 FR29).

use lean_obj::{Nat, Obj, Value};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

/// `List.get?Internal as i`: the element at `i`, `none` past the end.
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
pub fn syntax_get_elem_lam(stx: &Obj, i: &Obj) -> Obj {
    use lean_types::init::prelude::Syntax;
    crate::core_data::init::prelude::syntax_get_arg(Syntax::cast_ref(stx), Nat::cast_ref(i))
        .into_obj()
}
