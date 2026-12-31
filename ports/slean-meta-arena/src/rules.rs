//! The rules of `isDefEq`, `whnf` and instance search that supported Lean versions have
//! differently, as Lean v4.37.0 has them. Every version branch, and main, has its own version of
//! this file and the same callers, so that merging main into a branch cannot change one of them
//! unseen (spec 036 FR11): a rule that starts to differ moves here.

use crate::R;
use crate::defeq::{LB, implicit_config_traced, is_expr_def_eq_aux};
use crate::form::MetaForm;
use crate::simp::{self, SimpHost};
use crate::simp_arith::{from_expr, match_app_meta, of_nat_value};
use crate::synth::SynthHost;
use crate::typing::{is_always_zero, is_proof_quick, type_former_type_level};
use crate::{ArenaCtx, Checker, Config, FxHashSet, ReduceCtx, Transparency};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::decl::RecursorVal;
use slean_term::form::{LevelView, View, level_never_zero};
use slean_term::{
    BinderInfo, ExprId, ExprView, Integer, LevelId, LevelsId, NameId, Natural, Terms as _,
    TermsMut as _,
};

mod match_value;
mod motive;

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

/// `isArrowProposition'`'s result type that is a variable of the arrow (v4.37.0's `src/Lean/Meta/InferType.lean`), with
/// its number of arguments.
pub(crate) fn arrow_result_var<F: MetaForm>(m: &F, e: F::Expr) -> Option<(F::Index, usize)> {
    let (f, args) = m.head(e);
    match m.view(f) {
        View::BVar(i) => Some((i, args)),
        _ => None,
    }
}

/// `isArrowProposition'.checkProp e n` (v4.37.0's `src/Lean/Meta/InferType.lean`): whether `e` is `A₁ → … → Aₙ → Prop`, or a universe above it.
pub(crate) fn check_prop<F: MetaForm>(m: &mut F, e: F::Expr, n: usize) -> LB {
    match m.view(e) {
        View::Sort(u) if n == 0 => match m.level_view(u) {
            LevelView::Zero => LB::True,
            _ if level_never_zero(m, u) => LB::False,
            _ => LB::Undef,
        },
        View::Pi(_, _, b, _) if n > 0 => check_prop(m, b, n - 1),
        View::MData(_, x) => check_prop(m, x, n),
        View::App(f, x) => match m.view(f) {
            View::Const(c, _) if c == m.known(name!("outParam")) => check_prop(m, x, n),
            _ => LB::Undef,
        },
        _ => LB::Undef,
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
        in_type_class_resolution: true.into(),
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
    fn of_scientific(m: &Natural, negative: bool, e: &Natural, single: bool) -> FloatLit {
        let past = 1u64 << if single { 8 } else { 11 };
        let past = if negative {
            past + m.bits() as u64
        } else {
            past + 1
        };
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
    if let Some(a) = match_app_meta(chk, e, name!("OfScientific.ofScientific"), 5) {
        let ty = crate::typing::default_whnf(chk, a[0])?;
        let of = |chk: &mut Checker<'_, C>, e: ExprId, dotted: NameLit| {
            let name = C::static_name(chk, dotted);
            matches!(chk.st.expr_view(e), ExprView::Const(c, _) if c == name)
        };
        let single = of(chk, ty, name!("Float32"));
        if !single && !of(chk, ty, name!("Float")) {
            return Ok(None);
        }
        let sign = crate::offset::consume_mdata(chk, a[3]);
        let negative = of(chk, sign, name!("Bool.true"));
        if !negative && !of(chk, sign, name!("Bool.false")) {
            return Ok(None);
        }
        let Some(m) = from_expr(chk, a[2])? else {
            return Ok(None);
        };
        let e = from_expr(chk, a[4])?;
        return Ok(e.map(|e| FloatLit::of_scientific(&m, negative, &e, single)));
    }
    for (name, single) in [(name!("Float"), false), (name!("Float32"), true)] {
        if let Some((n, _)) = of_nat_value(chk, e, name)? {
            // `Float.ofNat n`: `OfScientific.ofScientific n false 0`.
            let zero = Natural::ZERO;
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
    let Some(a) = match_app_meta(chk, e, name!("Neg.neg"), 3) else {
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
    let mut any = |n: slean_term::NameId, of: &[NameLit]| {
        of.iter().any(|&dotted| C::static_name(chk, dotted) == n)
    };
    any(ty, &[name!("Float"), name!("Float32")])
        && any(
            f,
            &[
                name!("OfNat.ofNat"),
                name!("OfScientific.ofScientific"),
                name!("Neg.neg"),
            ],
        )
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

/// `kabstract`'s subterm `e` (v4.37.0's `src/Lean/Meta/KAbstract.lean`), whose traversal met instances of the
/// pattern's head and none that matched: noted in `unmatched`, not to be visited again until a match assigns
/// something.
pub(crate) fn note_unmatched<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    unmatched: &mut FxHashSet<ExprId>,
    e: ExprId,
) {
    if let ExprView::App(..)
    | ExprView::MData(..)
    | ExprView::Proj(..)
    | ExprView::Let(..)
    | ExprView::Lam(..)
    | ExprView::Pi(..) = chk.st.expr_view(e)
    {
        unmatched.insert(crate::eqv_key_of(chk, e));
    }
}

/// `MVarId.rewrite`'s test that its motive `fun _a : alpha => e_abst` is type correct (v4.37.0's
/// `src/Lean/Meta/Tactic/Rewrite.lean`): `checkMotive?`, else `check`, whose exception says why not.
pub(crate) fn check_motive<C: SynthHost>(
    chk: &mut Checker<'_, C>,
    alpha: ExprId,
    e_abst: ExprId,
    motive: ExprId,
) -> R<()> {
    if motive::check_motive(chk, alpha, e_abst)? {
        return Ok(());
    }
    crate::check::check_traced(chk, motive, crate::Transparency::All)
}

/// `simpProj e` past `reduceProj?` (v4.37.0's `src/Lean/Meta/Tactic/Simp/Main.lean`): the structure simplified
/// first; only its proof needs a motive, and without one `e` is `dsimp e`.
pub(crate) fn simp_proj_struct<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut simp::Simp,
    e: ExprId,
) -> R<simp::Res> {
    let (e_new, proof) = simp::simp_proj_arg(chk, s, e)?;
    let Some(h) = proof else {
        return Ok(simp::Res::of(e_new));
    };
    match simp::proj_motive(chk, e)? {
        Some(motive) => simp::proj_by_motive(chk, e, e_new, motive, h),
        None => Ok(simp::Res::of(simp::dsimp(chk, s, e)?)),
    }
}

/// The discriminants of a matcher application `simpMatchCore` compares its equations' patterns with (v4.37.0's
/// `src/Lean/Meta/Tactic/Simp/Rewrite.lean`).
pub(crate) struct MatchDiscrs {
    /// `getDiscrRange`'s start.
    first: usize,
    /// Each discriminant's value (`matchValueKey?`), where it is one.
    values: Vec<Option<match_value::MatchValue>>,
}

impl MatchDiscrs {
    /// Those of `e`, an application of the matcher `c`.
    pub(crate) fn of<C: SimpHost>(
        chk: &mut Checker<'_, C>,
        c: NameId,
        e: ExprId,
    ) -> R<MatchDiscrs> {
        let (first, n) = C::matcher_discrs(chk, c).unwrap_or((0.into(), 0.into()));
        let (_, args) = crate::app_spine_small(&chk.st, e);
        // (one that isn't there has no value)
        let first = first.min(args.len());
        let mut values = Vec::new();
        for &d in n.take(&args[first..]) {
            values.push(match_value::match_value(chk, d)?);
        }
        Ok(MatchDiscrs { first, values })
    }

    /// `skipMatchEqn info discrValues matchEq`: whether the equation theorem `eqn` cannot rewrite the application:
    /// one of its patterns is a value other than the discriminant's.
    pub(crate) fn rule_out<C: SimpHost>(
        &self,
        chk: &mut Checker<'_, C>,
        eqn: &simp::SimpThm,
    ) -> R<bool> {
        if self.values.iter().all(Option::is_none) {
            return Ok(false);
        }
        let Some(ExprView::Const(n, _)) = eqn.proof.map(|p| chk.st.expr_view(p)) else {
            return Ok(false);
        };
        let Some(info) = chk.find_or_load_const(n) else {
            return Ok(false);
        };
        // `(← getConstVal matchEq).type.getForallBody.eq?`
        let (_, mut ty) = crate::infer::const_val(chk, n, &info);
        while let ExprView::Pi(_, _, b, _) = chk.st.expr_view(ty) {
            ty = b;
        }
        let Some((_, lhs, _)) = crate::app_builder::eq_q(chk, ty) else {
            return Ok(false);
        };
        let (_, args) = crate::app_spine_small(&chk.st, lhs);
        for (i, value) in self.values.iter().enumerate() {
            let (Some(value), Some(&pat)) = (value, args.get(self.first + i)) else {
                continue;
            };
            if chk.st.expr(pat).loose_bvar_range() > 0 {
                continue;
            }
            if match_value::match_value(chk, pat)?.is_some_and(|p| p != *value) {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// The universe metavariables of a global instance (v4.37.0's `src/Lean/Meta/SynthInstance.lean`, `Instance.getVal`):
/// made each time the resolution tries the instance, none before.
#[derive(Clone, Copy, Debug)]
pub struct InstanceLevels;

impl InstanceLevels {
    /// `getInstancesLazy` finds an instance of `n` universe parameters: it makes nothing for it.
    pub(crate) fn found<C: ArenaCtx>(_chk: &mut Checker<'_, C>, _n: u32) -> InstanceLevels {
        InstanceLevels
    }

    /// The levels of the instance tried now.
    pub(crate) fn tried<C: ArenaCtx>(self, chk: &mut Checker<'_, C>, n: u32) -> Vec<LevelId> {
        chk.ctx.called(crate::beats::CANDIDATE_LEVEL * u64::from(n));
        (0..n)
            .map(|_| crate::synth::mk_fresh_level_mvar(chk))
            .collect()
    }

    /// The levels the traces show the instance `name` at: its own parameters.
    pub(crate) fn traced<C: ArenaCtx>(
        self,
        chk: &mut Checker<'_, C>,
        name: NameId,
        _n: u32,
    ) -> Vec<LevelId> {
        let Some(info) = chk.find_or_load_const(name) else {
            return Vec::new();
        };
        let (params, _) = crate::infer::const_val(chk, name, &info);
        params
            .into_iter()
            .map(|p| chk.st.intern_level(LevelView::Param(p)))
            .collect()
    }
}

/// Whether `isDefEqEtaStruct` compares a term with a constructor applied to `n` of its `all` parameters and fields:
/// since v4.37.0 (`src/Lean/Meta/ExprDefEq.lean`) also when some are missing ([`with_all_ctor_args`]).
pub(crate) fn eta_struct_takes(n: usize, all: usize) -> bool {
    n <= all
}

/// `isDefEqEtaStruct`'s `expandIfNeeded` (v4.37.0's `src/Lean/Meta/ExprDefEq.lean`): `k` on `a` and `b`, a
/// constructor applied to `n` of its `all` parameters and fields, both applied to variables for the missing ones.
pub(crate) fn with_all_ctor_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    a: ExprId,
    b: ExprId,
    (n, all): (usize, usize),
    k: impl FnOnce(&mut Checker<'_, C>, ExprId, ExprId) -> R<bool>,
) -> R<bool> {
    if n == all {
        return k(chk, a, b);
    }
    // The constructor's type is written `As → fields → I As`: `forallTelescope` finds every missing one.
    let ty = crate::infer::infer_type(chk, b)?;
    let how = crate::synth::Telescope {
        reducing: false,
        ..crate::synth::Telescope::ALL
    };
    crate::synth::telescope(chk, ty, how, |chk, xs, _| {
        if n + xs.len() != all {
            return crate::decline("isDefEqEtaStruct: other binders than the constructor's");
        }
        let (a, b) = (chk.st.mk_apps(a, xs), chk.st.mk_apps(b, xs));
        k(chk, a, b)
    })
}

/// Whether `c` is one of the functions that select one of their arguments by a condition, for [`smart_unfolding_cond`].
fn selects<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameId) -> bool {
    let known = [
        name!("Bool.and"),
        name!("Bool.or"),
        name!("cond"),
        name!("ite"),
        name!("dite"),
    ];
    known.into_iter().any(|n| C::static_name(chk, n) == c)
}

/// Whether [`smart_unfolding_cond`] may answer about an application of `f`, whatever its arguments are: `f` is one of these functions, or a metavariable, which can
/// have one for its value; perhaps with annotations around it.
pub fn may_select<C: ArenaCtx>(chk: &mut Checker<'_, C>, f: ExprId) -> bool {
    let f = chk.cleanup_annotations(f);
    match chk.st.expr_view(f) {
        ExprView::Const(c, _) => selects(chk, c),
        ExprView::MVar(_) => true,
        _ => false,
    }
}

/// `reduceSmartUnfoldingCond? e` (v4.37.0's `src/Lean/Meta/WHNF.lean`), where `smartUnfoldingReduce?` meets the
/// application `e`: the argument of `ite`, `dite`, `cond`, `Bool.and` or `Bool.or` that its condition selects, so that
/// a marked `match` in the other one is not asked to reduce.
pub fn smart_unfolding_cond<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let constant = |chk: &mut Checker<'_, C>, dotted: NameLit| {
        let (n, ls) = (C::static_name(chk, dotted), chk.st.intern_levels(&[]));
        chk.st.mk_const(n, ls)
    };
    // `match_expr e with`
    let e = crate::inst_if_mvar_app(chk, e);
    let mut f = chk.cleanup_annotations(e);
    while let ExprView::App(g, _) = chk.st.expr_view(f) {
        f = chk.cleanup_annotations(g);
    }
    let ExprView::Const(f, _) = chk.st.expr_view(f) else {
        return Ok(None);
    };
    if !selects(chk, f) {
        return Ok(None);
    }
    // The condition, and what it selects when it is `true` and when it is `false`.
    let (c, t, f) = if let Some(a) = match_app_meta(chk, e, name!("Bool.and"), 2) {
        (a[0], a[1], constant(chk, name!("Bool.false")))
    } else if let Some(a) = match_app_meta(chk, e, name!("Bool.or"), 2) {
        (a[0], constant(chk, name!("Bool.true")), a[1])
    } else if let Some(a) = match_app_meta(chk, e, name!("cond"), 4) {
        (a[1], a[2], a[3])
    } else {
        let (a, dependent) = match match_app_meta(chk, e, name!("ite"), 5) {
            Some(a) => (a, false),
            None => match match_app_meta(chk, e, name!("dite"), 5) {
                Some(a) => (a, true),
                None => return Ok(None),
            },
        };
        let decide = constant(chk, name!("Decidable.decide"));
        let d = chk.st.mk_apps(decide, &[a[1], a[2]]);
        chk.ctx.called(match dependent {
            false => crate::beats::SMART_ITE,
            true => crate::beats::SMART_DITE,
        });
        if !dependent {
            (d, a[3], a[4])
        } else {
            // `branch.beta #[declName c h (Eq.refl.{1} Bool b)]`
            let of = |chk: &mut Checker<'_, C>, branch, theorem, b| {
                let one = chk.st.intern_level(LevelView::Succ(LevelId::ZERO));
                let (n, ls) = (
                    C::static_name(chk, name!("Eq.refl")),
                    chk.st.intern_levels(&[one]),
                );
                let refl = chk.st.mk_const(n, ls);
                let (bool, b, h) = (
                    constant(chk, name!("Bool")),
                    constant(chk, b),
                    constant(chk, theorem),
                );
                let refl = chk.st.mk_apps(refl, &[bool, b]);
                let h = chk.st.mk_apps(h, &[a[1], a[2], refl]);
                crate::beta_rev(chk, branch, &[h], false)
            };
            let t = of(chk, a[3], name!("of_decide_eq_true"), name!("Bool.true"));
            (
                d,
                t,
                of(chk, a[4], name!("of_decide_eq_false"), name!("Bool.false")),
            )
        }
    };
    let c = chk.whnf(c)?;
    let ExprView::Const(c, _) = chk.st.expr_view(c) else {
        return Ok(None);
    };
    Ok(if c == C::static_name(chk, name!("Bool.true")) {
        Some(t)
    } else if c == C::static_name(chk, name!("Bool.false")) {
        Some(f)
    } else {
        None
    })
}

/// The theorem `reduceEqDiff`, `reduceLeDiff` and `reduceSubDiff` rewrite by where the two offsets `x` and `y` are the
/// same, with its arguments, the bases first: since v4.37.0 (`src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean`)
/// `cancel`, not `_le`, whose proof has the kernel compute their difference.
pub(crate) fn same_offsets<C: SimpHost>(
    _chk: &mut Checker<'_, C>,
    (cancel, _le): (NameLit, NameLit),
    bases: &[ExprId],
    (x, _y): (ExprId, ExprId),
) -> R<(NameLit, Vec<ExprId>)> {
    Ok((cancel, [bases, &[x]].concat()))
}

/// `simpForall`'s proof that the domain `d` is the simplified `rd` (v4.37.0's `src/Lean/Meta/Tactic/Simp/Main.lean`):
/// none of `d = d`.
pub(crate) fn domain_proof<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    d: ExprId,
    rd: &simp::Res,
) -> Option<ExprId> {
    rd.proof.filter(|_| !crate::defeq::eqv(chk, rd.expr, d))
}

/// The name of the theorem `name` of `simp +arith` (v4.37.0's `src/Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Simp.lean`):
/// its variant for the kernel's evaluation.
macro_rules! arith_theorem {
    ($name:literal) => {
        slean_base::name!(concat!($name, "_k"))
    };
}
pub(crate) use arith_theorem;

/// Whether `simp +arith` takes a relation (`≤`, `<`, `≥`, `>`, `∣`) of the type `ty` for one of `of`'s, before it
/// looks at the instance: since v4.37.0 (`src/Lean/Meta/Tactic/Simp/Arith/{Nat,Int}/Basic.lean`) the type itself.
pub(crate) fn relation_is_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    ty: ExprId,
    of: NameLit,
) -> bool {
    match_app_meta(chk, ty, of, 0).is_some()
}

/// `simp +arith`'s negated term `e` (`Neg.neg`) that it takes for the integer it denotes (v4.37.0's
/// `src/Lean/Meta/Tactic/Simp/Arith/Int/Basic.lean`): a negated numeral, not the negation of one.
pub(crate) fn negated_numeral<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<Integer>> {
    crate::simp_arith::int_from_expr(chk, e)
}

/// Whether `simp +arith` leaves an equation `p = 0` in normal form as it is before it tries to write it `x = y` or
/// `x = k`: since v4.37.0 (`src/Lean/Meta/Tactic/Simp/Arith/Int/Simp.lean`) after that.
pub(crate) const NORMAL_EQ_STAYS: bool = false;

/// Whether the runtime computes `2 ^ n` and `1 <<< n`, or ends the process: `checkExponent` and `checkShiftLeft`
/// refuse such an `n` since v4.37.0 (`src/Lean/Util/SafeExponentiation.lean`), whatever their options say.
pub fn fits_the_runtime(n: &Natural) -> bool {
    n.bits() <= 32
}

/// `Expr.toCtorIfLit` of the `String` literal `e` (v4.37.0's `src/Lean/Meta/WHNF.lean`), not reduced yet: Meta may
/// refuse to take a literal's constructor (`Config.stringLitToCtor`).
pub fn string_lit_ctor<C: ReduceCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    if !chk.ctx.string_lit_to_ctor() {
        return C::throw_string_lit_to_ctor(chk);
    }
    Ok(chk.string_lit_to_constructor(e))
}

#[cfg(test)]
mod tests {
    use super::FloatLit;
    use super::Natural;

    /// spec 036 FR11: a literal's value is the nearest float, ties to even, down to the smallest one, and
    /// infinity or zero past every float (as Lean v4.37.0's `Float.ofScientific` gives them).
    #[test]
    fn a_float_literal_is_the_nearest_float() {
        let lit = |m: u64, negative: bool, e: u32, single| {
            FloatLit::of_scientific(&Natural::from(m), negative, &Natural::from(e), single)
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
