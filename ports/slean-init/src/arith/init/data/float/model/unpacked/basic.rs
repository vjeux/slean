//! `Init.Data.Float.Model.Unpacked.Basic` (src/Init/Data/Float/Model/Unpacked/Basic.lean, Lean
//! v4.36.0): unpacked floats, whose mantissa and exponent are unbounded.

use lean_obj::{Int, Nat};
use lean_types::init::data::float::model::unpacked::basic::{UnpackedFloat, UnpackedFloatView};
use lean_types::init::data::float::model::unpacked::sign::Sign;
use lean_types::prelude::*;

/// `UnpackedFloat`, the ports' own copy (`mantissa_pos` erased).
pub(crate) enum Unpacked {
    /// `infinity sign`.
    Infinity(Sign),
    /// `notANumber`.
    NotANumber,
    /// `zero sign`.
    Zero(Sign),
    /// `finite sign mantissa exponent _`: `±mantissa * 2 ^ exponent`, `0 < mantissa`.
    Finite(Sign, Nat, Int),
}

impl Unpacked {
    pub(crate) fn of(f: &UnpackedFloat) -> Unpacked {
        match f.view() {
            UnpackedFloatView::Infinity { sign } => Unpacked::Infinity(sign),
            UnpackedFloatView::NotANumber => Unpacked::NotANumber,
            UnpackedFloatView::Zero { sign } => Unpacked::Zero(sign),
            UnpackedFloatView::Finite {
                sign,
                mantissa,
                exponent,
            } => Unpacked::Finite(sign, mantissa.clone(), exponent.clone()),
            UnpackedFloatView::_Phantom(n, _) => match n {},
        }
    }

    pub(crate) fn into_lean(self) -> UnpackedFloat {
        match self {
            Unpacked::Infinity(s) => UnpackedFloat::infinity(s),
            Unpacked::NotANumber => UnpackedFloat::not_a_number(),
            Unpacked::Zero(s) => UnpackedFloat::zero(s),
            Unpacked::Finite(s, m, e) => UnpackedFloat::finite(s, m, e),
        }
    }
}
