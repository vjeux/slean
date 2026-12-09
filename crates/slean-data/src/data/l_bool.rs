//! Lean/Data/LBool.lean: three-valued Booleans (`false`, `true`, `undef`).

use lean_obj::LString;
use lean_types::lean::data::l_bool::LBool;

/// `LBool.neg a`.
pub fn neg(a: LBool) -> LBool {
    match a {
        LBool::True => LBool::False,
        LBool::False => LBool::True,
        LBool::Undef => LBool::Undef,
    }
}
/// `LBool.and a b`: `b` when `a` is `true`, else `a`.
pub fn and(a: LBool, b: LBool) -> LBool {
    match a {
        LBool::True => b,
        _ => a,
    }
}
/// `LBool.toString a`.
pub fn to_string(a: LBool) -> LString {
    LString::new(match a {
        LBool::True => "true",
        LBool::False => "false",
        LBool::Undef => "undef",
    })
}
/// `Bool.toLBool b`.
pub fn bool_to_lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}
