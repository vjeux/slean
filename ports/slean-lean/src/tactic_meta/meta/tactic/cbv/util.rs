//! `Lean.Meta.Tactic.Cbv.Util` (`Lean/Meta/Tactic/Cbv/Util.lean`): predicates for ground literal
//! values (`isVal`, `isBuiltinValue`) and proof terms (`isProofTerm`) in `SymM`, which `cbvPre`
//! uses to short-circuit before its structural dispatch.

use crate::meta::basic::MetaOps;
use crate::meta::infer_type::LBool;
use crate::sym::lit_values as lv;
use crate::sym::simp::simp_m::{Res, sym};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{SimpM, SymM};
use lean_types::prelude::*;

crate::name! {
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
}

/// `isNatValue e`: `Sym.isNatValue e`.
pub fn is_nat_value(e: &Expr) -> bool {
    crate::sym::lit_values::is_nat_value(e)
}

/// `isStringValue e`.
pub fn is_string_value(e: &Expr) -> bool {
    lv::get_string_value(e).is_some()
}

/// `isIntValue e`.
pub fn is_int_value(e: &Expr) -> bool {
    lv::get_int_value(e).is_some()
}

/// `isBitVecValue e`.
pub fn is_bit_vec_value(e: &Expr) -> bool {
    lv::get_bitvec_value(e).is_some()
}

/// `isFinValue e`.
pub fn is_fin_value(e: &Expr) -> bool {
    lv::get_fin_value(e).is_some()
}

/// `isCharValue e`.
pub fn is_char_value(e: &Expr) -> bool {
    lv::get_char_value(e).is_some()
}

/// `isRatValue e`.
pub fn is_rat_value(e: &Expr) -> bool {
    lv::get_rat_value(e).is_some()
}

/// `isUInt8Value e` (`getUInt8Value? e` is `UInt8.ofNat <$> getNatValue? e`).
pub fn is_u_int8_value(e: &Expr) -> bool {
    lv::get_nat_value(e).is_some()
}

/// `isUInt16Value e`.
pub fn is_u_int16_value(e: &Expr) -> bool {
    lv::get_nat_value(e).is_some()
}

/// `isUInt32Value e`.
pub fn is_u_int32_value(e: &Expr) -> bool {
    lv::get_nat_value(e).is_some()
}

/// `isUInt64Value e`.
pub fn is_u_int64_value(e: &Expr) -> bool {
    lv::get_nat_value(e).is_some()
}

/// `isInt8Value e` (`getInt8Value? e` is `Int8.ofInt <$> getIntValue? e`).
pub fn is_int8_value(e: &Expr) -> bool {
    lv::get_int_value(e).is_some()
}

/// `isInt16Value e`.
pub fn is_int16_value(e: &Expr) -> bool {
    lv::get_int_value(e).is_some()
}

/// `isInt32Value e`.
pub fn is_int32_value(e: &Expr) -> bool {
    lv::get_int_value(e).is_some()
}

/// `isInt64Value e`.
pub fn is_int64_value(e: &Expr) -> bool {
    lv::get_int_value(e).is_some()
}

/// `isVal e`: whether `e` is a ground literal of one of the recognized builtin types (the list's
/// `any`, in its order).
pub fn is_val(e: &Expr) -> bool {
    let preds: [fn(&Expr) -> bool; 14] = [
        is_nat_value,
        is_string_value,
        is_int_value,
        is_bit_vec_value,
        is_fin_value,
        is_char_value,
        is_u_int8_value,
        is_u_int16_value,
        is_u_int32_value,
        is_u_int64_value,
        is_int8_value,
        is_int16_value,
        is_int32_value,
        is_int64_value,
    ];
    preds.iter().any(|p| p(e))
}

/// `isBuiltinValue e`: `.rfl (done := true)` for ground literal values, so the simplifier does not
/// recurse into them (it stops the evaluator from unfolding `OfNat.ofNat 2` further).
pub fn is_builtin_value(_d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    Ok(SResult::rfl(is_val(e), false))
}

/// `guardSimproc p s e`: `s e` when `p e`, `.rfl` otherwise.
pub fn guard_simproc(
    d: &mut SimpM<'_>,
    p: impl FnOnce(&Expr) -> bool,
    s: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    if p(e) {
        s(d, e)
    } else {
        Ok(SResult::rfl(false, false))
    }
}

/// `isAlwaysZero u`.
pub fn is_always_zero(u: &Level) -> bool {
    match u.view() {
        LevelView::Zero => true,
        LevelView::Mvar { .. } | LevelView::Param { .. } | LevelView::Succ { .. } => false,
        LevelView::Max { a0, a1 } => is_always_zero(a0) && is_always_zero(a1),
        LevelView::Imax { a1, .. } => is_always_zero(a1),
        _ => unreachable!(),
    }
}

/// `isProp e`, modified for `SymM` (`Sym.inferType`).
pub fn is_prop(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    match crate::meta::infer_type::is_prop_quick(s.inner_mut(), e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            let ty = crate::sym::infer_type::infer_type(s, e.clone())?;
            let ty = s.inner_mut().whnf_d(ty)?;
            match ty.view() {
                ExprView::Sort { u } => {
                    let u = crate::meta::imports::instantiate_level_mvars(s.inner_mut(), u.clone());
                    Ok(is_always_zero(&u))
                }
                _ => Ok(false),
            }
        }
    }
}

/// `isProof e`, modified for `SymM`.
pub fn is_proof(s: &mut SymM<'_>, e: &Expr) -> Res<bool> {
    match crate::meta::infer_type::is_proof_quick(s.inner_mut(), e)? {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => {
            let ty = crate::sym::infer_type::infer_type(s, e.clone())?;
            is_prop(s, &ty)
        }
    }
}

/// `isProofTerm e`: marks proof terms as done so the simplifier does not recurse into them.
pub fn is_proof_term(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    Ok(SResult::rfl(is_proof(sym(d), e)?, false))
}

/// `getListLitElems e acc`: the elements of a `List.cons`/`List.nil` chain after `acc`.
pub fn get_list_lit_elems(e: &Expr, acc: Vec<Expr>) -> Option<Vec<Expr>> {
    use crate::meta::expr_match::safe::{app_of, spine};
    let mut acc = acc;
    let mut e = e.clone();
    loop {
        let (head, args) = spine(&e);
        if app_of(&head, &args, LIST_NIL.get(), 1).is_some() {
            return Some(acc);
        }
        match app_of(&head, &args, LIST_CONS.get(), 3) {
            Some([_, a, rest]) => {
                acc.push(a.clone());
                e = rest.clone();
            }
            _ => return None,
        }
    }
}

/// `markAsDoneIfFailed r`.
pub fn mark_as_done_if_failed(r: SResult) -> SResult {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => SResult::rfl(true, context_dependent),
        ResultView::Step { .. } => r,
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::{LArray, Obj, Value};

    // The literal tests borrow their argument; `isStringValue` and `isVal` (below) own it.
    macro_rules! preds {
        ($($(#[$f_lean:meta])* $f:ident),*) => {$(
            $(#[$f_lean])* pub fn $f(e: &Expr) -> bool {
                super::$f(e)
            }
        )*};
    }
    preds!(
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isNatValue",
            boxed
        )]
        is_nat_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isIntValue",
            boxed
        )]
        is_int_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isBitVecValue",
            boxed
        )]
        is_bit_vec_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isFinValue",
            boxed
        )]
        is_fin_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isCharValue",
            boxed
        )]
        is_char_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isRatValue",
            boxed
        )]
        is_rat_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isUInt8Value",
            boxed
        )]
        is_u_int8_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isUInt16Value",
            boxed
        )]
        is_u_int16_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isUInt32Value",
            boxed
        )]
        is_u_int32_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isUInt64Value",
            boxed
        )]
        is_u_int64_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isInt8Value",
            boxed
        )]
        is_int8_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isInt16Value",
            boxed
        )]
        is_int16_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isInt32Value",
            boxed
        )]
        is_int32_value,
        #[lean_obj::lean_export(
            "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isInt64Value",
            boxed
        )]
        is_int64_value
    );

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isStringValue",
        boxed
    )]
    pub fn is_string_value(e: Expr) -> bool {
        super::is_string_value(&e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.isVal", boxed)]
    pub fn is_val(e: Expr) -> bool {
        super::is_val(&e)
    }

    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.Cbv.isBuiltinValue",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn is_builtin_value(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::is_builtin_value(d, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.guardSimproc", boxed)]
    pub fn guard_simproc(d: &mut SimpM<'_>, p: Obj, s: Obj, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        use lean_obj::closure::Closure;
        super::guard_simproc(
            d,
            |e| {
                let r = Closure::from_obj(p).apply1(e.clone().into_obj());
                lean_types::Boxed::<bool>::from_obj(r).get()
            },
            |d, e| crate::sym::simp::simp_m::call_simproc(d, &s, e.clone()),
            &e,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isAlwaysZero",
        boxed
    )]
    pub fn is_always_zero(u: &Level) -> bool {
        super::is_always_zero(u)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isProp",
        boxed
    )]
    pub fn is_prop(s: &mut SymM<'_>, e: Expr) -> Res<bool> {
        crate::tactic_meta::init_ports();
        super::is_prop(s, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.Util.0.Lean.Meta.Tactic.Cbv.isProof",
        boxed
    )]
    pub fn is_proof(s: &mut SymM<'_>, e: Expr) -> Res<bool> {
        crate::tactic_meta::init_ports();
        super::is_proof(s, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.isProofTerm", boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn is_proof_term(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::is_proof_term(d, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getListLitElems")]
    pub fn get_list_lit_elems(e: Expr, acc: LArray<Expr>) -> lean_types::Option<LArray<Expr>> {
        crate::tactic_meta::init_ports();
        let acc: Vec<Expr> = acc.iter().cloned().collect();
        lean_types::Option::from_option(super::get_list_lit_elems(&e, acc).map(LArray::from_vec))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.markAsDoneIfFailed")]
    pub fn mark_as_done_if_failed(r: SResult) -> SResult {
        super::mark_as_done_if_failed(r)
    }
}
