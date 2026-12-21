//! `Lean.Meta.Match.Value` (Lean v4.38.0-rc2's `Lean/Meta/Match/Value.lean`): which terms the match
//! compiler splits on with `caseValues`, and their normal forms (`normMatchValue`).

use crate::meta::basic::MetaM;
use crate::meta::lit_values as lv;
use crate::meta_match::util::*;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `isMatchValue e`: whether `e` is a term that the `match` compiler processes with
/// `caseValues`.
pub fn is_match_value(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    let e = instantiate_mvars(m, e.clone());
    if lv::get_nat_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_int_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_fin_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_bit_vec_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_string_value_q(&e).is_some() {
        return Ok(true);
    }
    if lv::get_byte_array_value_q(&e).is_some() {
        return Ok(true);
    }
    if lv::get_char_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_uint8_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_uint16_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_uint32_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_uint64_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_int8_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_int16_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_int32_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if lv::get_int64_value_q(m, &e)?.is_some() {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_float_value_q(m, e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    if crate::meta::lit_values::exports::get_float32_value_q(m, e)?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    Ok(false)
}

crate::static_name! {
    N_FLOAT_OF_BITS = "Float.ofBits";
    N_FLOAT32_OF_BITS = "Float32.ofBits";
}

/// `normMatchValue e`: a normal form of the match value `e`, such that two match values denote the
/// same value iff their normal forms are structurally equal. Distinct `Float`/`Float32` literals
/// can denote the same value (`5` and `5.0`), so they become `Float.ofBits`/`Float32.ofBits` of
/// their bit patterns, as their `DecidableEq` instances compare them. Other values are unchanged.
pub fn norm_match_value(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    use crate::data::vocab::expr::{mk_const, mk_raw_nat_lit};
    if let Some(x) = lv::get_float_value_q(m, e)? {
        return Ok(Expr::app(
            mk_const(N_FLOAT_OF_BITS.get().clone(), lean_types::List::nil()),
            mk_raw_nat_lit(lean_obj::Nat::from_u64(x.to_bits())),
        ));
    }
    if let Some(x) = lv::get_float32_value_q(m, e)? {
        return Ok(Expr::app(
            mk_const(N_FLOAT32_OF_BITS.get().clone(), lean_types::List::nil()),
            mk_raw_nat_lit(lean_obj::Nat::from_u64(u64::from(x.to_bits()))),
        ));
    }
    Ok(e.clone())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.normMatchValue", boxed)]
    pub fn norm_match_value(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::norm_match_value(m, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.isMatchValue", boxed)]
    pub fn is_match_value(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_match_value(m, &e)
    }
}
