//! Init/Data/ToString/Extra.lean (Lean 4, Apache 2.0): `List.toString` (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::to_string::basic::{ToString, ToStringApi};
use lean_types::{List, ListApi};

/// `List.toString l`: `[a, b, c]` of the elements' `toString`.
pub fn list_to_string(inst: ToString<Obj>, l: List<Obj>) -> LString {
    let f = Closure::cast_ref(ToStringApi::to_string(&inst));
    let parts: Vec<String> = l
        .iter()
        .map(|a| LString::from_obj(f.apply1(a.clone())).as_str().to_string())
        .collect();
    LString::new(&format!("[{}]", parts.join(", ")))
}
