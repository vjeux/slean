//! Init/Data/ToString/Extra.lean (Lean 4, Apache 2.0): `List.toString` (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::to_string::basic::{ToString, ToStringApi};
use lean_types::{List, ListApi};

/// `List.toString l`: `[a, b, c]` of the elements' `toString`.
#[lean_obj::lean_export("List.toString", erased = [0], red_arg(x1, x2))]
pub fn list_to_string(inst: ToString<Obj>, l: List<Obj>) -> LString {
    let f = Closure::cast_ref(ToStringApi::to_string(&inst));
    let mut out = LString::new("[");
    for (i, a) in l.iter().enumerate() {
        if i > 0 {
            out = out.append(", ");
        }
        out = out.append_string(&LString::from_obj(f.apply1(a.clone())));
    }
    out.append("]")
}

/// `instToStringByteArray`'s `toString bs` (`_lam_0`, over the closed `ToString UInt8`
/// instance): `bs.toList.toString`, `[1, 2, 3]`.
#[lean_obj::lean_export("instToStringByteArray._lam_0", boxed)]
pub fn inst_to_string_byte_array_lam(inst: Obj, bs: &Obj) -> Obj {
    let bytes = lean_obj::LByteArray::cast_ref(bs).as_slice();
    let l = List::from_vec(bytes.iter().map(|&b| Obj::boxed(b as usize)).collect());
    list_to_string(ToString::from_obj(inst), l).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insttostringbytearray_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instToStringByteArray___lam__0___boxed" / 2;
        pap fn p_l_insttostringuint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt8___lam__0___boxed" / 1;
        pap fn p_l_int_repr_boxed_0() -> lean_obj::closure::Closure = "l_Int_repr___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringByteArray", module = "Init.Data.ToString.Extra")] pub c_l_insttostringbytearray "instToStringByteArray" = {
        let v570_x_1 = obj(p_l_insttostringuint8_lam_0_boxed_0());
        obj(p_l_insttostringbytearray_lam_0_boxed_1(v570_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt", module = "Init.Data.ToString.Extra")] pub c_l_insttostringint "instToStringInt" = { obj(p_l_int_repr_boxed_0()) } }
}
