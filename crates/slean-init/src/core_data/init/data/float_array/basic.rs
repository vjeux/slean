//! Init/Data/FloatArray/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambdas of
//! `FloatArray`'s `GetElem` and `ToString` instances.

use lean_obj::{LFloatArray, Nat, Obj, Value};
use lean_types::{Boxed, BoxedApi as _, List, ListApi as _};

/// `instance : GetElem FloatArray Nat Float _`'s `getElem xs i _` (`_lam_0`): `xs.get i`.
#[lean_obj::lean_export("FloatArray.instGetElemNatFloatLtSize._lam_0", erased = [2], boxed)]
pub fn float_array_get_elem_nat_lam(xs: &Obj, i: &Obj) -> f64 {
    let i = Nat::cast_ref(i)
        .to_small()
        .expect("an index below the size");
    LFloatArray::cast_ref(xs).as_slice()[i]
}

/// `instance : GetElem FloatArray USize Float _`'s `getElem xs i _` (`_lam_0`): `xs.uget i`.
#[lean_obj::lean_export("FloatArray.instGetElemUSizeFloatLtNatToNatSize._lam_0", erased = [2], boxed)]
pub fn float_array_get_elem_usize_lam(xs: &Obj, i: usize) -> f64 {
    LFloatArray::cast_ref(xs).as_slice()[i]
}

/// `instance : ToString FloatArray := ⟨fun ds => ds.toList.toString⟩` (`_lam_0`, over the closed
/// `ToString Float` instance).
#[lean_obj::lean_export("instToStringFloatArray._lam_0", boxed)]
pub fn inst_to_string_float_array_lam(inst: Obj, ds: &Obj) -> Obj {
    let l = List::from_vec(
        LFloatArray::cast_ref(ds)
            .as_slice()
            .iter()
            .map(|&x| Boxed::new(x).into_obj())
            .collect(),
    );
    crate::core_data::init::data::to_string::extra::list_to_string(
        lean_types::init::data::to_string::basic::ToString::from_obj(inst),
        l,
    )
    .into_obj()
}
