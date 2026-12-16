//! Port of Lean v4.37.0-rc2's literal classification for `grind`: `Lean.Meta.isNatValue` and
//! `Lean.Meta.isNonZeroNatValue` (`src/Lean/Meta/LitValues.lean`, new in v4.37), and
//! `LitKind`/`getLitKind`, `isSIntValueInRange` and `isInterpreted`
//! (`src/Lean/Meta/Tactic/Grind/Types.lean`). `internalize` classifies applications with
//! `getLitKind`, `mkENode` marks interpreted terms with `isInterpreted` (spec 036 FR4).

#![forbid(unsafe_code)]

use crate::data::vocab::expr::{consume_mdata, get_app_fn, is_raw_nat_lit};
use crate::grind::handles::Res;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    NAT = "Nat",
    INT = "Int",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    UINT64 = "UInt64",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    INT64 = "Int64",
    FIN = "Fin",
    BITVEC = "BitVec",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    NEG_NEG = "Neg.neg",
    CHAR_OF_NAT = "Char.ofNat",
    BITVEC_OF_NAT = "BitVec.ofNat",
    BITVEC_OF_NAT_LT = "BitVec.ofNatLT",
}

/// `instantiateMVarsIfMVarApp e`: what `match_expr e`/`let_expr … ← e` do first.
fn inst_if_mvar_app(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    crate::meta::offset::instantiate_mvars_if_mvar_app(m, e)
}

fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    crate::meta::imports::whnf_d(m, e)
}

fn is_const_of(e: &Expr, n: &lean_types::init::prelude::Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `(← whnfD type).getAppFn.isConstOf ``Nat`.
fn whnf_d_is_nat(m: &mut MetaM<'_>, ty: &Expr) -> Res<bool> {
    let t = whnf_d(m, ty.clone())?;
    Ok(is_const_of(&get_app_fn(&t), NAT.get()))
}

/// The natural number of a raw `.lit (.natVal n)`.
fn nat_lit(e: &Expr) -> Option<Nat> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `Lean.Meta.isNatValue e` (v4.37): `true` if `getNatValue? e` is `some _`.
pub fn is_nat_value(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let e = consume_mdata(e);
    if is_raw_nat_lit(&e) {
        return Ok(true);
    }
    let e = inst_if_mvar_app(m, &e);
    let (h, args) = spine(&e);
    let Some([ty, n, _]) = app_of(&h, &args, OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    if !is_raw_nat_lit(&consume_mdata(n)) {
        return Ok(false);
    }
    whnf_d_is_nat(m, ty)
}

/// `Lean.Meta.isNonZeroNatValue e` (v4.37): `true` if `getNatValue? e` is `some n` with `n ≠ 0`.
pub fn is_non_zero_nat_value(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    let e = consume_mdata(e);
    if let Some(n) = nat_lit(&e) {
        return Ok(n != Nat::small(0));
    }
    let e = inst_if_mvar_app(m, &e);
    let (h, args) = spine(&e);
    let Some([ty, n, _]) = app_of(&h, &args, OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    let Some(n) = nat_lit(&consume_mdata(n)) else {
        return Ok(false);
    };
    if n == Nat::small(0) {
        return Ok(false);
    }
    whnf_d_is_nat(m, ty)
}

/// `LitKind` (v4.37): the literal applications `internalize` handles specially.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LitKind {
    NotLit,
    /// A `Nat`, `Int`, `Char`, `UInt8`–`UInt64` or `Int8`–`Int64` literal.
    NonParametric,
    /// An `OfNat.ofNat` literal of type `BitVec _` or `Fin _`.
    OfNatFinBitVec,
}

fn is_nonparametric_type(n: &lean_types::init::prelude::Name) -> bool {
    [
        NAT.get(),
        INT.get(),
        UINT8.get(),
        UINT16.get(),
        UINT32.get(),
        UINT64.get(),
        INT8.get(),
        INT16.get(),
        INT32.get(),
        INT64.get(),
    ]
    .iter()
    .any(|t| *t == n)
}

fn is_signed_int_type(n: &lean_types::init::prelude::Name) -> bool {
    [INT.get(), INT8.get(), INT16.get(), INT32.get(), INT64.get()]
        .iter()
        .any(|t| *t == n)
}

/// `getLitKind e` (Types.lean, v4.37).
pub fn get_lit_kind(m: &mut MetaM<'_>, e: &Expr) -> Res<LitKind> {
    let e = inst_if_mvar_app(m, e);
    let (h, args) = spine(&e);
    if let Some([ty, n, _]) = app_of(&h, &args, OF_NAT_OF_NAT.get(), 3) {
        if !is_raw_nat_lit(&consume_mdata(n)) {
            return Ok(LitKind::NotLit);
        }
        let ty_i = inst_if_mvar_app(m, ty);
        let (th, targs) = spine(&ty_i);
        if let Some([w]) = app_of(&th, &targs, BITVEC.get(), 1) {
            let w = whnf_d(m, w.clone())?;
            return Ok(if is_nat_value(m, &w)? {
                LitKind::OfNatFinBitVec
            } else {
                LitKind::NotLit
            });
        }
        if let Some([k]) = app_of(&th, &targs, FIN.get(), 1) {
            let k = whnf_d(m, k.clone())?;
            return Ok(if is_non_zero_nat_value(m, &k)? {
                LitKind::OfNatFinBitVec
            } else {
                LitKind::NotLit
            });
        }
        let t = whnf_d(m, ty.clone())?;
        let head = get_app_fn(&t);
        let ExprView::Const { decl_name, .. } = head.view() else {
            return Ok(LitKind::NotLit);
        };
        return Ok(if is_nonparametric_type(decl_name) {
            LitKind::NonParametric
        } else {
            LitKind::NotLit
        });
    }
    if let Some([_, _, a]) = app_of(&h, &args, NEG_NEG.get(), 3) {
        let a = inst_if_mvar_app(m, a);
        let (ah, aargs) = spine(&a);
        let Some([ty, n, _]) = app_of(&ah, &aargs, OF_NAT_OF_NAT.get(), 3) else {
            return Ok(LitKind::NotLit);
        };
        if !is_raw_nat_lit(&consume_mdata(n)) {
            return Ok(LitKind::NotLit);
        }
        let ty = consume_mdata(ty);
        let ExprView::Const { decl_name, .. } = ty.view() else {
            return Ok(LitKind::NotLit);
        };
        return Ok(if is_signed_int_type(decl_name) {
            LitKind::NonParametric
        } else {
            LitKind::NotLit
        });
    }
    if let Some([n]) = app_of(&h, &args, CHAR_OF_NAT.get(), 1) {
        return Ok(if is_nat_value(m, n)? {
            LitKind::NonParametric
        } else {
            LitKind::NotLit
        });
    }
    Ok(LitKind::NotLit)
}

/// `isSIntValueInRange declName v negative` (private): `v` (or `-v`) in range of the signed
/// fixed-width type `declName` (no other type is in range).
fn is_sint_value_in_range(
    decl_name: &lean_types::init::prelude::Name,
    v: &Nat,
    negative: bool,
) -> bool {
    let bits = if decl_name == INT8.get() {
        7
    } else if decl_name == INT16.get() {
        15
    } else if decl_name == INT32.get() {
        31
    } else if decl_name == INT64.get() {
        63
    } else {
        // `limit := 0`
        return if negative { false } else { false };
    };
    // `limit = 2 ^ bits` with `bits ≤ 63`: `v` is compared as a `u128` (larger values are out of range).
    let limit: u128 = 1u128 << bits;
    let Some(v) = v.to_u64().map(|x| x as u128) else {
        return false;
    };
    if negative {
        0 < v && v <= limit
    } else {
        v < limit
    }
}

/// `isInterpreted e` (Types.lean, v4.37): `True`, `False`, a string or raw natural literal, or a
/// literal in the normal form `grind` treats as a value.
pub fn is_interpreted(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    if crate::data::vocab::expr2::is_true(e) || crate::data::vocab::expr2::is_false(e) {
        return Ok(true);
    }
    if let ExprView::Lit { a0 } = e.view()
        && matches!(a0.view(), LiteralView::StrVal { .. })
    {
        return Ok(true);
    }
    if is_raw_nat_lit(&consume_mdata(e)) {
        return Ok(true);
    }
    let e = inst_if_mvar_app(m, e);
    let (h, args) = spine(&e);
    if let Some([ty, n, _]) = app_of(&h, &args, OF_NAT_OF_NAT.get(), 3) {
        let Some(v) = nat_lit(&consume_mdata(n)) else {
            return Ok(false);
        };
        let ty = consume_mdata(ty);
        return match ty.view() {
            ExprView::Const { decl_name, us } if us.iter().next().is_none() => Ok(decl_name
                == NAT.get()
                || decl_name == INT.get()
                || decl_name == UINT8.get()
                || decl_name == UINT16.get()
                || decl_name == UINT32.get()
                || decl_name == UINT64.get()
                || is_sint_value_in_range(decl_name, &v, false)),
            ExprView::App { r#fn, arg: k } => {
                let ExprView::Const { decl_name, us } = r#fn.view() else {
                    return Ok(false);
                };
                if us.iter().next().is_some() {
                    return Ok(false);
                }
                let is_fin = decl_name == FIN.get();
                if !(is_fin || decl_name == BITVEC.get()) {
                    return Ok(false);
                }
                let k = k.clone();
                if !is_nat_value(m, &k)? {
                    return Ok(false);
                }
                let k = whnf_d(m, k)?;
                if is_fin {
                    is_non_zero_nat_value(m, &k)
                } else {
                    is_nat_value(m, &k)
                }
            }
            _ => Ok(false),
        };
    }
    if let Some([ty, _, a]) = app_of(&h, &args, NEG_NEG.get(), 3) {
        // `let_expr … := a`: no instantiation (`meta := false`).
        let (ah, aargs) = spine(a);
        let Some([inner_type, n, _]) = app_of(&ah, &aargs, OF_NAT_OF_NAT.get(), 3) else {
            return Ok(false);
        };
        let ty = consume_mdata(ty);
        if consume_mdata(inner_type) != ty {
            return Ok(false);
        }
        let ExprView::Const { decl_name, us } = ty.view() else {
            return Ok(false);
        };
        if us.iter().next().is_some() {
            return Ok(false);
        }
        let Some(v) = nat_lit(&consume_mdata(n)) else {
            return Ok(false);
        };
        return Ok(decl_name == INT.get() || is_sint_value_in_range(decl_name, &v, true));
    }
    if let Some([n]) = app_of(&h, &args, CHAR_OF_NAT.get(), 1) {
        return is_nat_value(m, n);
    }
    if let Some([w, v]) = app_of(&h, &args, BITVEC_OF_NAT.get(), 2) {
        return Ok(is_nat_value(m, w)? && is_nat_value(m, v)?);
    }
    if let Some([w, v, _]) = app_of(&h, &args, BITVEC_OF_NAT_LT.get(), 3) {
        return Ok(is_nat_value(m, w)? && is_nat_value(m, v)?);
    }
    Ok(false)
}
