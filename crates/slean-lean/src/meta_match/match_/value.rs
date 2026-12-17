//! `Lean.Meta.Match.Value` (`Lean/Meta/Match/Value.lean`): which terms the match compiler
//! splits on with `caseValues`.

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

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.isMatchValue", boxed)]
    pub fn is_match_value(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_match_value(m, &e)
    }
}
