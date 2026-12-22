//! The rules of `isDefEq`, `whnf` and instance search that supported Lean versions have
//! differently, as Lean v4.37.0 has them. Every version branch, and main, has its own version of
//! this file and the same callers, so that merging main into a branch cannot change one of them
//! unseen (spec 036 FR11): a rule that starts to differ moves here.

use crate::defeq::{LB, implicit_config_traced, is_expr_def_eq_aux};
use crate::infer::{
    ArrowProp, is_always_zero, is_never_zero, is_proof_quick, type_former_type_level,
};
use crate::simp_arith::{from_expr, match_app_meta, of_nat_value};
use crate::{ArenaCtx, Checker, Config, Transparency};
use num_bigint::BigUint;
use num_traits::ToPrimitive as _;
use slean_kernel::R;
use slean_term::decl::RecursorVal;
use slean_term::{BinderInfo, ExprId, ExprView, LevelView, LevelsId, Terms as _};

/// `isDefEqArgsFirstPass`'s comparison of an implicit argument that is an unassigned metavariable
/// (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`): raised to `implicit` transparency, as the second
/// pass is.
pub(crate) fn first_pass_mvar_arg<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    bi: BinderInfo,
    x: ExprId,
    y: ExprId,
) -> R<bool> {
    let flags = chk.ctx.flags();
    if !(flags.respect_transparency && (bi == BinderInfo::InstImplicit || flags.implicit_bump)) {
        return is_expr_def_eq_aux(chk, x, y);
    }
    let cfg = implicit_config_traced(chk);
    C::with_config(chk, cfg, |chk| is_expr_def_eq_aux(chk, x, y))
}

/// `isArrowProposition'`'s result type that is a variable of the arrow (v4.37.0's
/// `src/Lean/Meta/InferType.lean`), with its number of arguments.
pub(crate) fn arrow_result_var<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    e: ExprId,
) -> Option<(u32, usize)> {
    let (f, nargs) = crate::app_head_arity(&chk.st, e);
    match chk.st.expr_view(f) {
        ExprView::BVar(i) => Some((i, nargs)),
        _ => None,
    }
}

/// `isArrowProposition'.checkProp e numArgs` (v4.37.0's `src/Lean/Meta/InferType.lean`).
pub(crate) fn check_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, n: usize) -> ArrowProp {
    match chk.st.expr_view(e) {
        ExprView::Sort(u) if n == 0 => {
            if is_never_zero(chk, u) {
                ArrowProp::No
            } else if matches!(chk.st.level_view(u), LevelView::Zero) {
                ArrowProp::Yes
            } else {
                ArrowProp::Unknown
            }
        }
        ExprView::Pi(_, _, b, _) if n > 0 => check_prop(chk, b, n - 1),
        ExprView::MData(_, x) => check_prop(chk, x, n),
        ExprView::App(f, a) => match chk.st.expr_view(f) {
            ExprView::Const(c, _) if c == C::static_name(chk, "outParam") => check_prop(chk, a, n),
            _ => ArrowProp::Unknown,
        },
        _ => ArrowProp::Unknown,
    }
}

/// `synthInstance?`'s configuration from `outer`, its caller's (v4.37.0's
/// `src/Lean/Meta/SynthInstance.lean`): `synthInstanceConfig`, which replaces all of `outer` but
/// the context's fields, and `withInTypeClassResolution`.
pub fn synth_instance_config(outer: Config) -> Config {
    Config {
        is_def_eq_stuck_ex: true,
        transparency: Transparency::Instances,
        fo_approx: true,
        ctx_approx: true,
        const_approx: false,
        config_univ_approx: false,
        in_type_class_resolution: true,
        ..outer.with_meta_defaults()
    }
}

/// `isDefEqI t s` (v4.37.0's `src/Lean/Meta/Basic.lean`): `isDefEq` at `implicit` transparency.
pub(crate) fn is_def_eq_i<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Implicit;
    C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, t, s))
}

/// A `Float` or `Float32` literal's value, by its bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatLit {
    /// A `Float`'s.
    Double(u64),
    /// A `Float32`'s.
    Single(u32),
}

impl FloatLit {
    /// `m * 10^e` or, with `negative`, `m * 10^-e` as a `Float32` where `single`, else as a `Float`
    /// (`Float.ofScientific`, `Float32.ofScientific`, v4.37.0's `src/Init/Data/OfScientific.lean`): the
    /// nearest one, ties to even, which is what Rust's parser gives; past the range that
    /// `UnpackedFloat.ofScientific` tests first, infinity or zero.
    fn of_scientific(m: &BigUint, negative: bool, e: &BigUint, single: bool) -> FloatLit {
        let past = 1u64 << if single { 8 } else { 11 };
        let past = if negative { past + m.bits() } else { past + 1 };
        let decimal = match e.to_u64().filter(|&e| e < past) {
            _ if m.bits() == 0 => "0".to_string(),
            Some(e) if negative => format!("{m}e-{e}"),
            Some(e) => format!("{m}e{e}"),
            None if negative => "0".to_string(),
            None => "inf".to_string(),
        };
        let number = "a decimal number";
        if single {
            FloatLit::Single(decimal.parse::<f32>().expect(number).to_bits())
        } else {
            FloatLit::Double(decimal.parse::<f64>().expect(number).to_bits())
        }
    }

    /// `-x`: the other sign bit.
    fn neg(self) -> FloatLit {
        match self {
            FloatLit::Double(b) => FloatLit::Double(b ^ 1 << 63),
            FloatLit::Single(b) => FloatLit::Single(b ^ 1 << 31),
        }
    }
}

/// `getFloatLit? e` and `getFloat32Lit? e` (v4.37.0's `src/Lean/Meta/LitValues.lean`).
fn unsigned_float_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<FloatLit>> {
    if let Some(a) = match_app_meta(chk, e, "OfScientific.ofScientific", 5) {
        let ty = crate::funinfo::default_whnf(chk, a[0])?;
        let of = |chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str| {
            let name = C::static_name(chk, dotted);
            matches!(chk.st.expr_view(e), ExprView::Const(c, _) if c == name)
        };
        let single = of(chk, ty, "Float32");
        if !single && !of(chk, ty, "Float") {
            return Ok(None);
        }
        let sign = crate::offset::consume_mdata(chk, a[3]);
        let negative = of(chk, sign, "Bool.true");
        if !negative && !of(chk, sign, "Bool.false") {
            return Ok(None);
        }
        let Some(m) = from_expr(chk, a[2])? else {
            return Ok(None);
        };
        let e = from_expr(chk, a[4])?;
        return Ok(e.map(|e| FloatLit::of_scientific(&m, negative, &e, single)));
    }
    for (name, single) in [("Float", false), ("Float32", true)] {
        if let Some((n, _)) = of_nat_value(chk, e, name)? {
            // `Float.ofNat n`: `OfScientific.ofScientific n false 0`.
            let zero = BigUint::ZERO;
            return Ok(Some(FloatLit::of_scientific(&n, false, &zero, single)));
        }
    }
    Ok(None)
}

/// `getFloatValue? e` and `getFloat32Value? e` (v4.37.0's `src/Lean/Meta/LitValues.lean`): the value of the `Float` or
/// `Float32` literal `e`, an `OfScientific` or `OfNat` application or `Neg.neg` of one.
pub fn float_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<FloatLit>> {
    if let Some(v) = unsigned_float_lit(chk, e)? {
        return Ok(Some(v));
    }
    let Some(a) = match_app_meta(chk, e, "Neg.neg", 3) else {
        return Ok(None);
    };
    Ok(unsigned_float_lit(chk, a[2])?.map(FloatLit::neg))
}

/// `isFloatLitCandidate e` (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`): an application, of a type written `Float` or
/// `Float32`, that can be a literal.
fn is_float_lit_candidate<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let mut args = Vec::new();
    let f = chk.st.app_spine(e, &mut args);
    let (ExprView::Const(f, _), Some(&ty)) = (chk.st.expr_view(f), args.first()) else {
        return false;
    };
    let ExprView::Const(ty, _) = chk.st.expr_view(ty) else {
        return false;
    };
    let mut any = |n: slean_term::NameId, of: &[&'static str]| {
        of.iter().any(|&dotted| C::static_name(chk, dotted) == n)
    };
    any(ty, &["Float", "Float32"])
        && any(f, &["OfNat.ofNat", "OfScientific.ofScientific", "Neg.neg"])
}

/// `isDefEqFloatLit t s` (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`): two float literals compared by their values, where
/// lazy delta reduction would unfold the model of floats on both sides.
pub(crate) fn is_def_eq_float_lit<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    if !(is_float_lit_candidate(chk, t) && is_float_lit_candidate(chk, s)) {
        return Ok(LB::Undef);
    }
    let Some(x) = float_lit(chk, t)? else {
        return Ok(LB::Undef);
    };
    let Some(y) = float_lit(chk, s)? else {
        return Ok(LB::Undef);
    };
    // `floatLitValuesEq?` compares two of one type.
    if std::mem::discriminant(&x) != std::mem::discriminant(&y) {
        return Ok(LB::Undef);
    }
    if x != y {
        return Ok(LB::False);
    }
    let unfolds = matches!(
        chk.ctx.config().transparency,
        Transparency::Default | Transparency::All
    );
    Ok(if unfolds { LB::True } else { LB::Undef })
}

/// `isMajorProof` (v4.37.0's `src/Lean/Meta/WHNF.lean`): whether the major premise `major` of recursor `rv` at the
/// levels `ls` is a proof. Where `isProofQuick` cannot tell, the levels do: a type with as many universe parameters
/// as the recursor has only proofs, and another one's own type, at the levels past the motive's, says it.
fn is_major_proof<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    rv: &RecursorVal,
    ls: LevelsId,
    major: ExprId,
) -> R<bool> {
    match is_proof_quick(chk, major)? {
        LB::True => return Ok(true),
        LB::False => return Ok(false),
        LB::Undef => {}
    }
    let induct = chk.major_induct(rv);
    let Some(info) = induct.and_then(|c| chk.find_or_load_const(c)) else {
        return crate::decline("isMajorProof: no type of the major premise");
    };
    let (ty, params) = (info.cval().ty, info.cval().level_params.clone());
    let ls = chk.st.levels(ls).to_vec();
    if params.len() == ls.len() {
        return Ok(true);
    }
    // `recLvls.tail!` of no levels panics: the port on Lean's terms does.
    let Some(ls) = ls.get(1..).filter(|ls| ls.len() == params.len()) else {
        return crate::decline("isMajorProof: other levels than the type's");
    };
    // `isPropFormerType`
    let ty = chk.instantiate_level_params(ty, &params, ls);
    let level = type_former_type_level(chk, ty)?;
    Ok(level.is_some_and(|u| is_always_zero(chk, u)))
}

/// `reduceRec` (v4.37.0's `src/Lean/Meta/WHNF.lean`): what recursor `rv`, at the levels `ls`, finds its rule by, of
/// its major premise: `major` reduced unless it is a proof (that of `Acc.rec` and `WellFounded.rec` at `default` is
/// its caller's).
pub fn major_for_its_rule<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    rv: &RecursorVal,
    ls: LevelsId,
    major: ExprId,
) -> R<ExprId> {
    if is_major_proof(chk, rv, ls, major)? {
        Ok(major)
    } else {
        chk.whnf(major)
    }
}

/// `toCtorWhenStructure` (v4.37.0's `src/Lean/Meta/WHNF.lean`): whether recursor `rv` takes its major premise, no
/// constructor application and of the structure type `_ty`, for the constructor applied to its projections: when it
/// eliminates into every sort, for then it has another number of universe parameters than the first type of its block.
pub fn expands_major<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    rv: &RecursorVal,
    _ty: ExprId,
) -> R<bool> {
    let first = rv.all.first().copied();
    let Some(first) = first.and_then(|c| chk.find_or_load_const(c)) else {
        // `recVal.all.head!` of an empty list panics: the port on Lean's terms does.
        return crate::decline("toCtorWhenStructure: a recursor of no type");
    };
    Ok(rv.cval.level_params.len() != first.cval().level_params.len())
}

#[cfg(test)]
mod tests {
    use super::FloatLit;
    use num_bigint::BigUint;

    /// spec 036 FR11: a literal's value is the nearest float, ties to even, down to the smallest one, and
    /// infinity or zero past every float (as Lean v4.37.0's `Float.ofScientific` gives them).
    #[test]
    fn a_float_literal_is_the_nearest_float() {
        let lit = |m: u64, negative: bool, e: u32, single| {
            FloatLit::of_scientific(&BigUint::from(m), negative, &BigUint::from(e), single)
        };
        let double = |x: f64| FloatLit::Double(x.to_bits());
        let single = |x: f32| FloatLit::Single(x.to_bits());
        for (m, negative, e, x, y) in [
            (0, false, 5, 0.0, 0.0),
            (1, true, 1, 0.1, 0.1),
            (10, true, 2, 0.1, 0.1),
            (
                9007199254740993,
                false,
                0,
                9007199254740992.0,
                9007199254740992.0,
            ),
            (1, false, 300, 1e300, f32::INFINITY),
            (1, false, 9999, f64::INFINITY, f32::INFINITY),
            (5, true, 324, f64::from_bits(1), 0.0),
            (2, true, 324, 0.0, 0.0),
            (1, true, 45, 1e-45, f32::from_bits(1)),
            (3, true, 9999, 0.0, 0.0),
        ] {
            assert_eq!(lit(m, negative, e, false), double(x), "{m} {negative} {e}");
            assert_eq!(lit(m, negative, e, true), single(y), "{m} {negative} {e}");
        }
        assert_eq!(lit(0, false, 0, false).neg(), double(-0.0));
        assert_eq!(lit(15, true, 1, true).neg(), single(-1.5));
    }
}
