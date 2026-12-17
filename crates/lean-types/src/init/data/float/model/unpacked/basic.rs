//! Lean module `Init.Data.Float.Model.Unpacked.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Float.Model.UnpackedFloat")]
#[derive(LeanRepr)]
#[lean(skip(Repr), skip(Elim))]
#[lean(reprctor = "Float.Model.UnpackedFloat.infinity", variant = Infinity, args(sign))]
#[lean(reprctor = "Float.Model.UnpackedFloat.notANumber", variant = NotANumber, args())]
#[lean(reprctor = "Float.Model.UnpackedFloat.zero", variant = Zero, args(sign))]
#[lean(reprctor = "Float.Model.UnpackedFloat.finite", variant = Finite, args(sign, mantissa, exponent, _))]
pub enum UnpackedFloat {
    Infinity {
        #[lean(scalar = u8)]
        sign: crate::init::data::float::model::unpacked::sign::Sign,
    },
    NotANumber,
    Zero {
        #[lean(scalar = u8)]
        sign: crate::init::data::float::model::unpacked::sign::Sign,
    },
    Finite {
        #[lean(scalar = u8)]
        sign: crate::init::data::float::model::unpacked::sign::Sign,
        mantissa: lean_obj::Nat,
        exponent: lean_obj::Int,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct UnpackedFloat;
}
