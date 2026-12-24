//! The rules of `isDefEq`, `whnf` and instance search that supported Lean versions have
//! differently, as Lean v4.35.0 has them. Every version branch, and main, has its own version of
//! this file and the same callers, so that merging main into a branch cannot change one of them
//! unseen (spec 036 FR11): a rule that starts to differ moves here.

use crate::R;
use crate::defeq::{LB, implicit_config_traced, is_expr_def_eq_aux};
use crate::infer::{ArrowProp, infer_type};
use crate::{ArenaCtx, Checker, Config, Transparency};
use slean_base::name;
use slean_term::decl::RecursorVal;
use slean_term::{BinderInfo, ExprId, ExprView, LevelId, LevelView, LevelsId, Terms as _};

/// `isDefEqArgsFirstPass`'s comparison of an implicit argument that is an unassigned metavariable
/// (v4.35.0's `src/Lean/Meta/ExprDefEq.lean`): raised to `implicit` transparency, as the second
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

/// `isArrowProposition'`'s result type that is a variable of the arrow (v4.35.0's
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

/// `isArrowProposition'.checkProp e` (v4.35.0's `src/Lean/Meta/InferType.lean`), which has no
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

/// `synthInstance?`'s configuration from `outer`, its caller's (v4.35.0's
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

/// `isDefEqI t s` (v4.35.0's `src/Lean/Meta/Basic.lean`): `isDefEq` at `instances` transparency.
pub(crate) fn is_def_eq_i<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, t, s))
}

/// `isDefEqFloatLit t s` (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`), asked where v4.37.0's `isExprDefEqExpensive`
/// asks it: two float literals compared by their values. v4.35.0 has no such rule.
#[inline(always)]
pub(crate) fn is_def_eq_float_lit<C: ArenaCtx>(
    _chk: &mut Checker<'_, C>,
    _t: ExprId,
    _s: ExprId,
) -> R<LB> {
    Ok(LB::Undef)
}

/// `reduceRec` (v4.35.0's `src/Lean/Meta/WHNF.lean`): what recursor `_rv`, at the levels `_ls`, finds its rule by, of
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

/// `toCtorWhenStructure` (v4.35.0's `src/Lean/Meta/WHNF.lean`): whether recursor `_rv` takes its major premise, no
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
