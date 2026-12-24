//! The rules of `isDefEq`, `whnf` and instance search that supported Lean versions have
//! differently, as Lean v4.33.1 has them. Every version branch, and main, has its own version of
//! this file and the same callers, so that merging main into a branch cannot change one of them
//! unseen (spec 036 FR11): a rule that starts to differ moves here.

use crate::R;
use crate::defeq::{LB, is_expr_def_eq_aux};
use crate::infer::{ArrowProp, infer_type};
use crate::{ArenaCtx, Checker, Config, Transparency};
use slean_base::name;
use slean_base::names::NameLit;
use slean_kernel::NativeValue;
use slean_term::decl::RecursorVal;
use slean_term::{
    BinderInfo, ExprId, ExprView, LevelId, LevelView, LevelsId, Terms as _, TermsMut as _,
};

/// `isDefEqArgsFirstPass`'s comparison of an implicit argument that is an unassigned metavariable
/// (v4.33.1's `src/Lean/Meta/ExprDefEq.lean`): at the current transparency.
pub(crate) fn first_pass_mvar_arg<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    _: BinderInfo,
    x: ExprId,
    y: ExprId,
) -> R<bool> {
    is_expr_def_eq_aux(chk, x, y)
}

/// `isArrowProposition'`'s result type that is a variable of the arrow (v4.33.1's
/// `src/Lean/Meta/InferType.lean`), with its number of arguments: the bare variable only.
pub(crate) fn arrow_result_var<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    e: ExprId,
) -> Option<(u32, usize)> {
    match chk.st.expr_view(e) {
        ExprView::BVar(i) => Some((i, 0)),
        _ => None,
    }
}

/// `isArrowProposition'.checkProp e` (v4.33.1's `src/Lean/Meta/InferType.lean`), which has no
/// arguments and reads through no metadata.
pub(crate) fn check_prop<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, _: usize) -> ArrowProp {
    match chk.st.expr_view(e) {
        ExprView::Sort(u) if slean_term::form::level_never_zero(chk, u) => ArrowProp::No,
        ExprView::Sort(u) if matches!(chk.st.level_view(u), LevelView::Zero) => ArrowProp::Yes,
        ExprView::App(f, a) => match chk.st.expr_view(f) {
            ExprView::Const(c, _) if c == C::static_name(chk, name!("outParam")) => {
                check_prop(chk, a, 0)
            }
            _ => ArrowProp::Unknown,
        },
        _ => ArrowProp::Unknown,
    }
}

/// `synthInstance?`'s configuration from `outer`, its caller's (v4.33.1's
/// `src/Lean/Meta/SynthInstance.lean`): `outer` with what the search sets, and
/// `withInTypeClassResolution`.
pub fn synth_instance_config(outer: Config) -> Config {
    Config {
        is_def_eq_stuck_ex: true,
        transparency: Transparency::Instances,
        fo_approx: true,
        ctx_approx: true,
        const_approx: false,
        config_univ_approx: false,
        in_type_class_resolution: true.into(),
        ..outer
    }
}

/// `isDefEqI t s` (v4.33.1's `src/Lean/Meta/Basic.lean`): `isDefEq` at `instances` transparency.
pub(crate) fn is_def_eq_i<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, t, s))
}

/// The constants whose applications `whnf` reduces though nothing unfolds them: `reduceNative?`'s,
/// at `Bool` and at `Nat`.
pub const NATIVE_REDUCTIONS: [NameLit; 2] = [name!("Lean.reduceBool"), name!("Lean.reduceNat")];

/// `reduceNative? e` (v4.33.1's `src/Lean/Meta/WHNF.lean`): what the compiled code of `c` computes,
/// for `Lean.reduceBool c` and `Lean.reduceNat c`.
pub fn reduce_native<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let ExprView::App(f, c) = chk.st.expr_view(e) else {
        return Ok(None);
    };
    let (ExprView::Const(f, _), ExprView::Const(c, _)) = (chk.st.expr_view(f), chk.st.expr_view(c))
    else {
        return Ok(None);
    };
    let [bool_fn, nat_fn] = NATIVE_REDUCTIONS.map(|n| C::static_name(chk, n));
    if f != bool_fn && f != nat_fn {
        return Ok(None);
    }
    Ok(Some(match C::eval_native(chk, c, f == nat_fn)? {
        NativeValue::Bool(b) => {
            let n = C::static_name(
                chk,
                if b {
                    name!("Bool.true")
                } else {
                    name!("Bool.false")
                },
            );
            chk.st.mk_const(n, LevelsId::EMPTY)
        }
        NativeValue::Nat(n) => crate::offset::mk_nat_lit(chk, &n),
    }))
}

/// `isDefEqNative t s` (v4.33.1's `src/Lean/Meta/ExprDefEq.lean`).
pub(crate) fn is_def_eq_native<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    t: ExprId,
    s: ExprId,
) -> R<LB> {
    let t2 = reduce_native(chk, t)?;
    let s2 = reduce_native(chk, s)?;
    if t2.is_none() && s2.is_none() {
        return Ok(LB::Undef);
    }
    Ok(LB::of(is_expr_def_eq_aux(
        chk,
        t2.unwrap_or(t),
        s2.unwrap_or(s),
    )?))
}

/// `isDefEqFloatLit t s` (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`), asked where v4.37.0's `isExprDefEqExpensive`
/// asks it: two float literals compared by their values. v4.33.1 has no such rule.
#[inline(always)]
pub(crate) fn is_def_eq_float_lit<C: ArenaCtx>(
    _chk: &mut Checker<'_, C>,
    _t: ExprId,
    _s: ExprId,
) -> R<LB> {
    Ok(LB::Undef)
}

/// `reduceRec` (v4.33.1's `src/Lean/Meta/WHNF.lean`): what recursor `_rv`, at the levels `_ls`, finds its rule by, of
/// its major premise: `major` reduced (that of `Acc.rec` and `WellFounded.rec` at `default` is its caller's).
#[inline]
pub fn major_for_its_rule<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    _rv: &RecursorVal,
    _ls: LevelsId,
    major: ExprId,
) -> R<ExprId> {
    chk.whnf(major)
}

/// `toCtorWhenStructure` (v4.33.1's `src/Lean/Meta/WHNF.lean`): whether recursor `_rv` takes its major premise, no
/// constructor application and of the structure type `ty`, for the constructor applied to its projections: when it
/// is no proof.
pub fn expands_major<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    _rv: &RecursorVal,
    ty: ExprId,
) -> R<bool> {
    let sort = infer_type(chk, ty)?;
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    cfg.can_unfold_at_matcher = false;
    let sort = C::with_config(chk, cfg, |chk| chk.whnf(sort))?;
    Ok(!matches!(chk.st.expr_view(sort), ExprView::Sort(l) if l == LevelId::ZERO))
}
