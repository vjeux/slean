//! `Init.Data.Int.Repr` (src/Init/Data/Int/Repr.lean, Lean v4.36.0): integers in decimal.

use lean_obj::{Int, LString};

/// `Int.repr i`: `Nat.repr m` for `ofNat m`, `"-" ++ Nat.repr (m + 1)` for `negSucc m`.
#[lean_obj::lean_export("Int.repr", boxed)]
pub fn repr(i: &Int) -> LString {
    LString::new(&i.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::{int, nat};

    /// spec 002 FR29: integers print in decimal, a negative one with a minus sign.
    #[test]
    fn integers_print_in_decimal() {
        assert_eq!(repr(&int(0)).as_str(), "0");
        assert_eq!(repr(&int(42)).as_str(), "42");
        assert_eq!(repr(&int(-1)).as_str(), "-1");
        assert_eq!(repr(&int(i64::MIN)).as_str(), "-9223372036854775808");
        let big = Int::of_nat(&nat(10).pow(&nat(30))).neg();
        assert_eq!(repr(&big).as_str(), "-1000000000000000000000000000000");
    }
}

/// `Int.instRepr`'s `reprPrec i prec` (`_lam_0`): `i.repr`, parenthesized at application
/// precedence when negative (`Repr.addAppParen`).
#[lean_obj::lean_export("Int.instRepr._lam_0", boxed)]
pub fn int_inst_repr_lam(i: &lean_obj::Obj, prec: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    int_repr_prec(Int::cast_ref(i), lean_obj::Nat::cast_ref(prec))
}

/// `reprPrec i prec` of an `Int` (`Int.instRepr`), shared with the fixed-width signed integers'
/// `Repr` (`reprPrec i.toInt prec`).
pub fn int_repr_prec(i: &Int, prec: &lean_obj::Nat) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let f = Format::text(repr(i));
    if *i < Int::from_i64(0) {
        crate::core_data::init::data::repr::repr_add_app_paren(f, prec).into_obj()
    } else {
        f.into_obj()
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_int_instrepr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int_instRepr___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instRepr", module = "Init.Data.Int.Repr")] pub c_l_int_instrepr "Int.instRepr" = { obj(p_l_int_instrepr_lam_0_boxed_0()) } }
}
