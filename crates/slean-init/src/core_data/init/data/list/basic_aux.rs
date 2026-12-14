//! Init/Data/List/BasicAux.lean (Lean 4, Apache 2.0): `List.head!` and `List.getLast!`
//! (spec 002 FR29).

use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Inhabited;
use lean_types::prelude::*;

/// Lean's `panic msg` with the `Inhabited` instance's default (an `Inhabited` is its value).
fn panic_default(inst: &Inhabited<Obj>, msg: &str) -> Obj {
    lean_obj::lean_h::panic_fn_borrowed(inst.as_obj(), LString::new(msg))
}

/// `List.head!`: the first element, else the panic `empty list`.
pub fn list_head_bang(inst: &Inhabited<Obj>, l: &List<Obj>) -> Obj {
    match l.iter().next() {
        Some(a) => a.clone(),
        None => panic_default(
            inst,
            "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
        ),
    }
}

/// `List.getLast!`: the last element, else the panic `empty list`.
pub fn list_get_last_bang(inst: &Inhabited<Obj>, l: &List<Obj>) -> Obj {
    match l.iter().last() {
        Some(a) => a.clone(),
        None => panic_default(
            inst,
            "PANIC at List.getLast! Init.Data.List.BasicAux:64:13: empty list",
        ),
    }
}
