//! Init/Data/ToString/Extra.lean (Lean 4, Apache 2.0): `List.toString` (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::to_string::basic::{ToString, ToStringApi};
use lean_types::{List, ListApi};

/// `List.toString l`: `[a, b, c]` of the elements' `toString`.
#[lean_obj::lean_export("List.toString", erased = [0], red_arg(x1, x2))]
pub fn list_to_string(inst: ToString<Obj>, l: List<Obj>) -> LString {
    let f = Closure::cast_ref(ToStringApi::to_string(&inst));
    let parts: Vec<String> = l
        .iter()
        .map(|a| LString::from_obj(f.apply1(a.clone())).as_str().to_string())
        .collect();
    LString::new(&format!("[{}]", parts.join(", ")))
}

/// `instToStringByteArray`'s `toString bs` (`_lam_0`, over the closed `ToString UInt8`
/// instance): `bs.toList.toString`, `[1, 2, 3]`.
#[lean_obj::lean_export("instToStringByteArray._lam_0", boxed)]
pub fn inst_to_string_byte_array_lam(inst: Obj, bs: &Obj) -> Obj {
    let bytes = lean_obj::LByteArray::cast_ref(bs).as_slice();
    let l = List::from_vec(bytes.iter().map(|&b| Obj::boxed(b as usize)).collect());
    list_to_string(ToString::from_obj(inst), l).into_obj()
}
