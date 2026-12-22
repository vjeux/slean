//! Lean/Data/LBool.lean: three-valued Booleans (`false`, `true`, `undef`).

use lean_obj::LString;
use lean_types::lean::data::l_bool::LBool;

/// `LBool.neg a`.
#[lean_obj::lean_export("Lean.LBool.neg", boxed, repr(x0 = u8), ret_repr = u8)]
pub fn neg(a: LBool) -> LBool {
    match a {
        LBool::True => LBool::False,
        LBool::False => LBool::True,
        LBool::Undef => LBool::Undef,
    }
}
/// `LBool.and a b`: `b` when `a` is `true`, else `a`.
#[lean_obj::lean_export("Lean.LBool.and", boxed, repr(x0 = u8, x1 = u8), ret_repr = u8)]
pub fn and(a: LBool, b: LBool) -> LBool {
    match a {
        LBool::True => b,
        _ => a,
    }
}
/// `LBool.toString a`.
#[lean_obj::lean_export("Lean.LBool.toString", boxed, repr(x0 = u8))]
pub fn to_string(a: LBool) -> LString {
    LString::new(match a {
        LBool::True => "true",
        LBool::False => "false",
        LBool::Undef => "undef",
    })
}
/// `Bool.toLBool b`.
#[lean_obj::lean_export("Lean.Bool.toLBool", boxed, ret_repr = u8)]
pub fn bool_to_lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

/// `toLBoolM x` (src/Lean/Data/LBool.lean): `pure (← x).toLBool`.
#[lean_obj::lean_export("Lean.toLBoolM", erased = [0], red_arg(x1, x2))]
pub fn to_lbool_m(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let d = crate::data::monad::Dict::new(&inst);
    d.bind_with(x, vec![d.inst()], |c, b| {
        // `Bool.toLBool`: `false` → `.false` (0), `true` → `.true` (1), as boxed scalars
        let l = if b.unbox() == Some(1) { 1 } else { 0 };
        crate::data::monad::Dict::of(&c[0]).pure(lean_obj::Obj::boxed(l))
    })
}

lean_obj::import! {
    pap fn lbool_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_LBool_toString___boxed" / 1;
}

/// `instance : ToString LBool := ⟨toString⟩`: `LBool.toString`'s closure.
#[lean_obj::lean_export("Lean.LBool.instToString", module = "Lean.Data.LBool")]
pub fn inst_to_string() -> lean_obj::Obj {
    lean_obj::Value::into_obj(lbool_to_string_pap())
}
