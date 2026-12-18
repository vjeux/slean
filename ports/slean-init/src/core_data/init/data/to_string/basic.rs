//! Init/Data/ToString/Basic.lean (Lean 4, Apache 2.0): the compiled lambdas of its `ToString`
//! instances (spec 002 FR29), untyped as compiled lambdas are.

use crate::core_data::init::data::format::basic::{def_width, pretty};
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};

/// `addParenHeuristic s`: `s` unchanged when it starts with a bracket or has no whitespace,
/// else parenthesized.
fn add_paren_heuristic(s: LString) -> LString {
    let t = s.as_str();
    if ["(", "[", "{", "#["].iter().any(|p| t.starts_with(p)) {
        return s;
    }
    // `Char.isWhitespace`: space, tab, carriage return, line feed.
    if !t.chars().any(|c| matches!(c, ' ' | '\t' | '\r' | '\n')) {
        return s;
    }
    LString::new(&format!("({t})"))
}

/// `toString a` through the instance (a `ToString` is its function).
fn to_string_with(inst: &Obj, a: Obj) -> LString {
    LString::from_obj(Closure::cast_ref(inst).apply1(a))
}

/// `instToStringBool`'s `toString b` (`_lam_0`).
#[lean_obj::lean_export("instToStringBool._lam_0", boxed)]
pub fn inst_to_string_bool_lam(b: u8) -> Obj {
    LString::new(if b != 0 { "true" } else { "false" }).into_obj()
}

/// `instToStringFormat`'s `toString f` (`_lam_0`): the format at the default width.
#[lean_obj::lean_export("instToStringFormat._lam_0")]
pub fn inst_to_string_format_lam(f: Obj) -> Obj {
    pretty(
        Format::from_obj(f),
        &def_width(),
        Nat::small(0),
        Nat::small(0),
    )
    .into_obj()
}

/// `instToStringString`'s `toString s` (`_lam_0`): the string itself.
#[lean_obj::lean_export("instToStringString._lam_0", boxed)]
pub fn inst_to_string_string_lam(s: &Obj) -> Obj {
    s.clone()
}

/// `instToStringOption`'s `toString o` (`_redArg._lam_0`): `none`, else `(some <a>)`.
#[lean_obj::lean_export("instToStringOption._redArg._lam_0")]
pub fn inst_to_string_option_lam(inst: Obj, o: Obj) -> Obj {
    match lean_types::Option::<Obj>::from_obj(o).get() {
        None => LString::new("none").into_obj(),
        Some(a) => {
            let s = add_paren_heuristic(to_string_with(&inst, a.clone()));
            LString::new(&format!("(some {})", s.as_str())).into_obj()
        }
    }
}

/// `instToStringProd`'s `toString (a, b)` (`_redArg._lam_0`): `(<a>, <b>)`.
#[lean_obj::lean_export("instToStringProd._redArg._lam_0")]
pub fn inst_to_string_prod_lam(inst_a: Obj, inst_b: Obj, p: Obj) -> Obj {
    let p = Prod::<Obj, Obj>::from_obj(p);
    let a = to_string_with(&inst_a, p.fst().clone());
    let b = to_string_with(&inst_b, p.snd().clone());
    LString::new(&format!("({}, {})", a.as_str(), b.as_str())).into_obj()
}

/// `instToStringUInt16`'s `toString` (`instToStringUInt16._lam_0`): `n.toNat`'s decimal digits.
#[lean_obj::lean_export("instToStringUInt16._lam_0", boxed)]
pub fn inst_to_string_uint16_lam_0(n: u16) -> LString {
    crate::core_data::init::data::repr::nat_repr_fast(Nat::small(usize::from(n)))
}

/// `instToStringUInt32`'s `toString` (`instToStringUInt32._lam_0`): `n.toNat`'s decimal digits.
#[lean_obj::lean_export("instToStringUInt32._lam_0", boxed)]
pub fn inst_to_string_uint32_lam_0(n: u32) -> LString {
    crate::core_data::init::data::repr::nat_repr_fast(Nat::small(n as usize))
}

/// `instToStringUInt8._lam_0 n`: `Nat.repr n.toNat` (decimal).
#[lean_obj::lean_export("instToStringUInt8._lam_0", boxed)]
pub fn inst_to_string_uint8_lam(n: u8) -> Obj {
    crate::core_data::init::data::repr::nat_repr_fast(Nat::small(n as usize)).into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `instToStringUInt16`'s and `instToStringUInt32`'s `toString` (their
    /// `_lam_0`, which the generated instances close over) write the number's decimal digits,
    /// extremes included.
    #[test]
    fn uint16_and_uint32_to_string_write_decimal_digits() {
        assert_eq!(inst_to_string_uint16_lam_0(0).as_str(), "0");
        assert_eq!(inst_to_string_uint16_lam_0(u16::MAX).as_str(), "65535");
        assert_eq!(inst_to_string_uint32_lam_0(7).as_str(), "7");
        assert_eq!(inst_to_string_uint32_lam_0(u32::MAX).as_str(), "4294967295");
    }
}

/// `instToStringChar`'s `toString c` (`_lam_0`): `String.singleton c`.
#[lean_obj::lean_export("instToStringChar._lam_0", boxed)]
pub fn inst_to_string_char_lam(c: u32) -> Obj {
    let c = char::from_u32(c).unwrap_or('A');
    LString::new("").push(c).into_obj()
}

/// `instToStringPUnit`'s `toString ()` (`_lam_0`): `"()"`.
#[lean_obj::lean_export("instToStringPUnit._lam_0")]
pub fn inst_to_string_punit_lam(_u: Obj) -> Obj {
    LString::new("()").into_obj()
}

/// `instToStringUInt64`'s `toString n` (`_lam_0`): the decimal digits.
#[lean_obj::lean_export("instToStringUInt64._lam_0", boxed)]
pub fn inst_to_string_uint64_lam(n: u64) -> Obj {
    LString::new(&n.to_string()).into_obj()
}

/// `instToStringUSize`'s `toString n` (`_lam_0`): the decimal digits.
#[lean_obj::lean_export("instToStringUSize._lam_0", boxed)]
pub fn inst_to_string_usize_lam(n: usize) -> Obj {
    LString::new(&n.to_string()).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_insttostringbool_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringBool___lam__0___boxed" / 1;
        pap fn p_l_insttostringchar_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringChar___lam__0___boxed" / 1;
        pap fn p_l_insttostringformat_lam_0_0() -> lean_obj::closure::Closure = "l_instToStringFormat___lam__0" / 1;
        pap fn p_l_insttostringpunit_lam_0_0() -> lean_obj::closure::Closure = "l_instToStringPUnit___lam__0" / 1;
        pap fn p_l_insttostringstring_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringString___lam__0___boxed" / 1;
        pap fn p_l_insttostringuint16_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt16___lam__0___boxed" / 1;
        pap fn p_l_insttostringuint32_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt32___lam__0___boxed" / 1;
        pap fn p_l_insttostringuint64_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt64___lam__0___boxed" / 1;
        pap fn p_l_insttostringuint8_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUInt8___lam__0___boxed" / 1;
        pap fn p_l_insttostringusize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instToStringUSize___lam__0___boxed" / 1;
        pap fn p_l_nat_reprfast_0() -> lean_obj::closure::Closure = "l_Nat_reprFast" / 1;
        pap fn p_l_substring_raw_internal_tostring_boxed_0() -> lean_obj::closure::Closure = "l_Substring_Raw_Internal_toString___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringBool", module = "Init.Data.ToString.Basic")] pub c_l_insttostringbool "instToStringBool" = { obj(p_l_insttostringbool_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringChar", module = "Init.Data.ToString.Basic")] pub c_l_insttostringchar "instToStringChar" = { obj(p_l_insttostringchar_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringFormat", module = "Init.Data.ToString.Basic")] pub c_l_insttostringformat "instToStringFormat" = { obj(p_l_insttostringformat_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringNat", module = "Init.Data.ToString.Basic")] pub c_l_insttostringnat "instToStringNat" = { c_l_insttostringnat_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_insttostringnat_closed_0 "instToStringNat._closed_0" = { obj(p_l_nat_reprfast_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringPUnit", module = "Init.Data.ToString.Basic")] pub c_l_insttostringpunit "instToStringPUnit" = { obj(p_l_insttostringpunit_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUnit", module = "Init.Data.ToString.Basic")] pub c_l_insttostringunit "instToStringUnit" = { obj(p_l_insttostringpunit_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringRaw", module = "Init.Data.ToString.Basic")] pub c_l_insttostringraw "instToStringRaw" = { obj(p_l_substring_raw_internal_tostring_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringRaw_1", module = "Init.Data.ToString.Basic")] pub c_l_insttostringraw_1 "instToStringRaw_1" = { c_l_insttostringnat_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringString", module = "Init.Data.ToString.Basic")] pub c_l_insttostringstring "instToStringString" = { obj(p_l_insttostringstring_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUInt16", module = "Init.Data.ToString.Basic")] pub c_l_insttostringuint16 "instToStringUInt16" = { obj(p_l_insttostringuint16_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUInt32", module = "Init.Data.ToString.Basic")] pub c_l_insttostringuint32 "instToStringUInt32" = { obj(p_l_insttostringuint32_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUInt64", module = "Init.Data.ToString.Basic")] pub c_l_insttostringuint64 "instToStringUInt64" = { obj(p_l_insttostringuint64_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUInt8", module = "Init.Data.ToString.Basic")] pub c_l_insttostringuint8 "instToStringUInt8" = { obj(p_l_insttostringuint8_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringUSize", module = "Init.Data.ToString.Basic")] pub c_l_insttostringusize "instToStringUSize" = { obj(p_l_insttostringusize_lam_0_boxed_0()) } }
}
