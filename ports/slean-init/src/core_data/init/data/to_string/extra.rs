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

/// `instReprByteArray`'s `reprPrec bs _` (`_lam_0`): `Format.text bs.quote`.
#[lean_obj::lean_export("instReprByteArray._lam_0", boxed)]
pub fn inst_repr_byte_array_lam(bs: &Obj, _prec: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let q = lean_types::derive::byte_array_quote(lean_obj::LByteArray::cast_ref(bs).as_slice());
    Format::text(LString::new(&q)).into_obj()
}

/// `instQuoteByteArrayByteStrLitKind`'s `quote bs` (`_lam_0`): `⟨Syntax.mkLit byteStrLitKind bs.quote⟩`.
#[lean_obj::lean_export("instQuoteByteArrayByteStrLitKind._lam_0", boxed)]
pub fn inst_quote_byte_array_lam(kind: Obj, bs: &Obj) -> Obj {
    use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _};
    let q = lean_types::derive::byte_array_quote(lean_obj::LByteArray::cast_ref(bs).as_slice());
    crate::core_data::init::meta::defs::syntax_mk_lit(
        Name::from_obj(kind),
        LString::new(&q),
        SourceInfo::none(),
    )
    .into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{obj, s};
    lean_obj::import! {
        pap fn p_l_insttostringbytearray_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instToStringByteArray___lam__0___boxed" / 2;
        pap fn p_l_insttostringuint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt8___lam__0___boxed" / 1;
        pap fn p_l_int_repr_boxed_0() -> lean_obj::closure::Closure = "l_Int_repr___boxed" / 1;
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_instquotebytearraybytestrlitkind_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instQuoteByteArrayByteStrLitKind___lam__0___boxed" / 2;
        pap fn p_l_instreprbytearray_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprByteArray___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringByteArray", module = "Init.Data.ToString.Extra")] pub c_l_insttostringbytearray "instToStringByteArray" = {
        let v570_x_1 = obj(p_l_insttostringuint8_lam_0_boxed_0());
        obj(p_l_insttostringbytearray_lam_0_boxed_1(v570_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringInt", module = "Init.Data.ToString.Extra")] pub c_l_insttostringint "instToStringInt" = { obj(p_l_int_repr_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instQuoteByteArrayByteStrLitKind", module = "Init.Data.ToString.Extra")] pub c_l_instquotebytearraybytestrlitkind "instQuoteByteArrayByteStrLitKind" = {
        let x_1 = c_l_instquotebytearraybytestrlitkind_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_instquotebytearraybytestrlitkind_closed_0 "instQuoteByteArrayByteStrLitKind._closed_0" = {
        let x_1 = s("byteStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_instquotebytearraybytestrlitkind_closed_1 "instQuoteByteArrayByteStrLitKind._closed_1" = {
        let x_1 = c_l_instquotebytearraybytestrlitkind_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_instquotebytearraybytestrlitkind_closed_2 "instQuoteByteArrayByteStrLitKind._closed_2" = {
        let x_1 = c_l_instquotebytearraybytestrlitkind_closed_1();
        let x_2 = obj(p_l_instquotebytearraybytestrlitkind_lam_0_boxed_1(x_1.clone()));
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprByteArray", module = "Init.Data.ToString.Extra")] pub c_l_instreprbytearray "instReprByteArray" = {
        let x_1 = c_l_instreprbytearray_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_instreprbytearray_closed_0 "instReprByteArray._closed_0" = {
        let x_1 = obj(p_l_instreprbytearray_lam_0_boxed_0());
        x_1
    } }
}
