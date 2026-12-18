//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, part four: equational
//! E-matching theorems (`mkEMatchEqTheoremCore`, `mkEMatchEqBwdTheoremCore`, `mkEMatchEqTheorem`,
//! `mkEMatchEqTheoremsForDef?`), theorems from declarations (`getProofFor`, `mkEMatchTheorem`,
//! `mkEMatchTheoremForDecl`), `inferEMatchProofType`, `splitWhileForbidden`, `mkEqBwdPattern`, and
//! the kind printers (`toAttributeCore`, `toAttribute`, `explainFailure`, `isEqLhs`,
//! `isDefault`).
//!
//! Safe code over MetaM and lean-types views; entries from export!.

use crate::grind::handles::Res;
/// The `EMatchTheorem` item this file calls (its port).
mod emt {
    pub use crate::grind::emt_misc::is_match_congr_eq_const;
}
use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_of, spine};
use crate::name;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremConstraint, EMatchTheoremKind, EMatchTheoremKindView,
    SymbolPriorities,
};
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    NOT = "Not",
    AND = "And",
    OR = "Or",
    EQ = "Eq",
    IFF = "Iff",
    HEQ = "HEq",
    EQ_BWD_PATTERN = "Lean.Grind.eqBwdPattern",
    CLS_PATTERN = "grind.debug.ematch.pattern",
}

/// `mkEqBwdPattern u α lhs rhs`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEqBwdPattern")]
pub fn mk_eq_bwd_pattern(u: List<Level>, alpha: Expr, lhs: Expr, rhs: Expr) -> Expr {
    let c = Expr::r#const(EQ_BWD_PATTERN.get().clone(), u);
    [alpha, lhs, rhs].into_iter().fold(c, Expr::app)
}

/// `splitWhileForbidden pat`: the pattern split through `Not`, `And`, `Or` and the equalities.
pub fn split_while_forbidden(pat: &Expr) -> Vec<Expr> {
    let (f, args) = spine(pat);
    if let Some(a) = app_of(&f, &args, NOT.get(), 1) {
        return split_while_forbidden(&a[0]);
    }
    for (n, k, i, j) in [
        (AND.get(), 2, 0, 1),
        (OR.get(), 2, 0, 1),
        (EQ.get(), 3, 1, 2),
        (IFF.get(), 2, 0, 1),
        (HEQ.get(), 4, 1, 3),
    ] {
        if let Some(a) = app_of(&f, &args, n, k) {
            let mut l = split_while_forbidden(&a[i]);
            l.extend(split_while_forbidden(&a[j]));
            return l;
        }
    }
    vec![pat.clone()]
}

/// `preprocessMatchCongrEqType type` (private): in a `match` congruence equation, each
/// discriminant `a` with a hypothesis `h : a = v` (or `HEq a v`) becomes the generalization gadget
/// `Grind.genPattern h a v` (or `genHEqPattern`) in the equation's left-hand side.
fn preprocess_match_congr_eq_type(m: &mut MetaM<'_>, ty: Expr) -> Res<Expr> {
    use crate::meta::expr_match::safe::app_args_m;
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    let ty0 = ty.clone();
    m.forall_telescope_reducing(ty, false, false, |m, hs, result_type| {
        let lhs = if let Some(a) = app_args_m(m, &result_type, EQ.get(), 3) {
            a[1].clone()
        } else if let Some(a) = app_args_m(m, &result_type, HEQ.get(), 4) {
            a[1].clone()
        } else {
            return Ok(ty0);
        };
        let (lhs_fn, mut args) = app_fn_args(&lhs);
        let decl_name = match lhs_fn.view() {
            lean_types::lean::expr::ExprView::Const { decl_name, .. } => decl_name.clone(),
            _ => return Ok(ty0),
        };
        let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut()).clone();
        let Some(info) = crate::meta::imports::get_matcher_info_q(&env, &decl_name) else {
            return Ok(ty0);
        };
        // `MatcherInfo.getDiscrRange`: after the parameters and the motive.
        let start = info
            .num_params()
            .to_small()
            .unwrap_or(usize::MAX)
            .saturating_add(1);
        let stop = start.saturating_add(info.num_discrs().to_small().unwrap_or(0));
        for h in hs {
            let h_ty = m.infer_type(h.clone())?;
            let (f, h_args) = spine(&crate::meta::offset::instantiate_mvars_if_mvar_app(
                m, &h_ty,
            ));
            if let Some(a) = app_of(&f, &h_args, EQ.get(), 3) {
                let (alpha, l, r) = (a[0].clone(), a[1].clone(), a[2].clone());
                for i in start..stop {
                    if args
                        .get(i)
                        .is_some_and(|x| slean_leanobj::expr_eq::expr_eqv(&l, x))
                    {
                        let us = const_levels(&f);
                        args[i] = crate::grind::e_match_theorem::mk_gen_pattern(
                            us,
                            alpha,
                            h.clone(),
                            l,
                            r,
                        );
                        break;
                    }
                }
            } else if let Some(a) = app_of(&f, &h_args, HEQ.get(), 4) {
                let (alpha, l, beta, r) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
                for i in start..stop {
                    if args
                        .get(i)
                        .is_some_and(|x| slean_leanobj::expr_eq::expr_eqv(&l, x))
                    {
                        let us = const_levels(&f);
                        args[i] = crate::grind::e_match_theorem::mk_gen_heq_pattern(
                            us,
                            alpha,
                            beta,
                            h.clone(),
                            l,
                            r,
                        );
                        break;
                    }
                }
            }
        }
        let lhs_new = args.into_iter().fold(lhs_fn, Expr::app);
        let (result_fn, mut result_args) = app_fn_args(&result_type);
        if result_args.len() > 1 {
            result_args[1] = lhs_new;
        }
        let result_type = result_args.into_iter().fold(result_fn, Expr::app);
        crate::meta::binding::mk_forall_fvars(
            m,
            &LArray::from_vec(hs.to_vec()),
            result_type,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

/// `e.getAppFn` and `e.getAppArgs` (no annotation cleanup).
fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut f = e.clone();
    let mut args = Vec::new();
    while let lean_types::lean::expr::ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let next = r#fn.clone();
        f = next;
    }
    args.reverse();
    (f, args)
}

/// `f.constLevels!` (`[]` for a non-constant, after Lean's panic).
fn const_levels(f: &Expr) -> List<Level> {
    match f.view() {
        lean_types::lean::expr::ExprView::Const { us, .. } => us.clone(),
        _ => List::nil(),
    }
}

/// `inferEMatchProofType proof gen` (private).
fn infer_ematch_proof_type(m: &mut MetaM<'_>, proof: &Expr, r#gen: bool) -> Res<Expr> {
    let ty = crate::grind::meta_calls::infer_type(m, proof.clone())?;
    if emt::is_match_congr_eq_const(m.inner_mut(), proof.clone())? {
        preprocess_match_congr_eq_type(m, ty)
    } else if r#gen {
        detect_generalized_patterns_q(m, ty)
    } else {
        Ok(ty)
    }
}

fn trace(
    m: &mut MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::core::rt::trace::trace(m, CLS_PATTERN.get(), msg)
}

/// `mkEMatchEqTheoremCore origin levelParams proof normalizePattern useLhs gen showInfo`: the
/// equation's left- (or right-) hand side as its pattern.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchEqTheoremCore", boxed)]
pub fn mk_ematch_eq_theorem_core(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    normalize_pattern: bool,
    use_lhs: bool,
    r#gen: bool,
    show_info: bool,
) -> Res<EMatchTheorem> {
    let ty = infer_ematch_proof_type(m, &proof, r#gen)?;
    let o = origin.clone();
    let (num_params, patterns) = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
        let d = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &ty);
        let (f, args) = spine(&d);
        let (lhs, rhs) = if let Some(a) = app_of(&f, &args, EQ.get(), 3) {
            (a[1].clone(), a[2].clone())
        } else if let Some(a) = app_of(&f, &args, IFF.get(), 2) {
            (a[0].clone(), a[1].clone())
        } else if let Some(a) = app_of(&f, &args, HEQ.get(), 4) {
            (a[1].clone(), a[3].clone())
        } else {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid E-matching equality theorem, conclusion must be an equality",
                    indent_expr(&ty)
                ),
            );
        };
        let pat = if use_lhs { lhs } else { rhs };
        {
            let (op, p) = (crate::grind::theorems::pp(o.clone()), pat.clone());
            trace(m, || {
                m!(
                    "mkEMatchEqTheoremCore: origin: ",
                    op,
                    ", pat: ",
                    p,
                    ", useLhs: ",
                    if use_lhs { "true" } else { "false" }
                )
            })?;
        }
        let pat = crate::grind::emt_collect::preprocess_pattern(m, pat, normalize_pattern)?;
        if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), CLS_PATTERN.get()) {
            let cfg = crate::grind::e_match_theorem::norm_config();
            let n = crate::grind::normalizer::normalize_imp(m, pat.clone(), cfg)?;
            let p = pat.clone();
            trace(m, || {
                m!("mkEMatchEqTheoremCore: after preprocessing: ", p, ", ", n)
            })?;
        }
        let xs_arr = LArray::from_vec(xs.to_vec());
        let pats = split_while_forbidden(&slean_leanobj::abstract_::abstract_(&pat, &xs_arr));
        Ok((Nat::from_u64(xs.len() as u64), List::from_vec(pats)))
    })?;
    let kind = if use_lhs {
        EMatchTheoremKind::eq_lhs(r#gen)
    } else {
        EMatchTheoremKind::eq_rhs(r#gen)
    };
    crate::grind::emt_core::mk_ematch_theorem_core(
        m,
        origin,
        level_params,
        num_params,
        proof,
        patterns,
        kind,
        List::nil(),
        show_info,
        false,
    )
}

/// `mkEMatchEqBwdTheoremCore origin levelParams proof showInfo`: the whole equation (as
/// `Grind.eqBwdPattern`) as the pattern.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchEqBwdTheoremCore", boxed)]
pub fn mk_ematch_eq_bwd_theorem_core(
    m: &mut MetaM<'_>,
    origin: Origin,
    level_params: LArray<Name>,
    proof: Expr,
    show_info: bool,
) -> Res<EMatchTheorem> {
    let ty = infer_ematch_proof_type(m, &proof, false)?;
    let (num_params, patterns) = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
        let (f, args) = spine(&ty);
        let Some(a) = app_of(&f, &args, EQ.get(), 3) else {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid E-matching `←=` theorem, conclusion must be an equality",
                    indent_expr(&ty)
                ),
            );
        };
        let us = match f.view() {
            lean_types::lean::expr::ExprView::Const { us, .. } => us.clone(),
            _ => List::nil(),
        };
        let pat = mk_eq_bwd_pattern(us, a[0].clone(), a[1].clone(), a[2].clone());
        let pat = crate::grind::emt_collect::preprocess_pattern(m, pat, true)?;
        let xs_arr = LArray::from_vec(xs.to_vec());
        let pat = slean_leanobj::abstract_::abstract_(&pat, &xs_arr);
        Ok((Nat::from_u64(xs.len() as u64), List::from_vec(vec![pat])))
    })?;
    crate::grind::emt_core::mk_ematch_theorem_core(
        m,
        origin,
        level_params,
        num_params,
        proof,
        patterns,
        EMatchTheoremKind::eq_bwd(),
        List::nil(),
        show_info,
        false,
    )
}

/// `getProofFor declName` (private): the theorem's constant at its universe parameters.
fn get_proof_for(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Expr> {
    use lean_types::lean::declaration::ConstantValApi as _;
    // `getConstVal declName`, as Lean's `getProofFor`: the signature, which an asynchronous
    // theorem has before its proof. `getConstInfo` waited for the proof, and the attribute runs
    // right after the theorem's header, so every `@[grind]` theorem serialized the elaboration
    // of its own proof (Init/Data/List/Lemmas.lean: 5.3 s wall against 2.9 s with the ports off).
    let info = crate::meta::imports::get_const_val(m, decl_name.clone())?;
    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut());
    if !crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        let ty = info.r#type().clone();
        if !crate::grind::meta_calls::is_prop(m, ty)? {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid E-matching theorem `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`, type is not a proposition"
                ),
            );
        }
    }
    let us: Vec<Level> = info
        .level_params()
        .iter()
        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
        .collect();
    Ok(Expr::r#const(decl_name.clone(), List::from_vec(us)))
}

/// `mkEMatchTheorem declName numParams patterns kind minIndexable cnstrs`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchTheorem", boxed)]
pub fn mk_ematch_theorem(
    m: &mut MetaM<'_>,
    decl_name: Name,
    num_params: Nat,
    patterns: List<Expr>,
    kind: EMatchTheoremKind,
    min_indexable: bool,
    cnstrs: List<EMatchTheoremConstraint>,
) -> Res<EMatchTheorem> {
    let proof = get_proof_for(m, &decl_name)?;
    crate::grind::emt_core::mk_ematch_theorem_core(
        m,
        Origin::decl(decl_name),
        LArray::new(),
        num_params,
        proof,
        patterns,
        kind,
        cnstrs,
        false,
        min_indexable,
    )
}

/// `mkEMatchEqTheorem declName normalizePattern useLhs gen showInfo`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchEqTheorem", boxed)]
pub fn mk_ematch_eq_theorem(
    m: &mut MetaM<'_>,
    decl_name: Name,
    normalize_pattern: bool,
    use_lhs: bool,
    r#gen: bool,
    show_info: bool,
) -> Res<EMatchTheorem> {
    let proof = get_proof_for(m, &decl_name)?;
    mk_ematch_eq_theorem_core(
        m,
        Origin::decl(decl_name),
        LArray::new(),
        proof,
        normalize_pattern,
        use_lhs,
        r#gen,
        show_info,
    )
}

/// `EMatchTheoremKind.toAttributeCore kind`.
pub fn to_attribute_core(kind: &EMatchTheoremKind) -> &'static str {
    use EMatchTheoremKindView as V;
    match kind.view() {
        V::EqLhs { r#gen: true } => "= gen",
        V::EqLhs { r#gen: false } => "=",
        V::EqRhs { r#gen: true } => "=_ gen",
        V::EqRhs { r#gen: false } => "=_",
        V::EqBoth { r#gen: false } => "_=_",
        V::EqBoth { r#gen: true } => "_=_ gen",
        V::EqBwd => "←=",
        V::Fwd => "→",
        V::Bwd { r#gen: false } => "←",
        V::Bwd { r#gen: true } => "← gen",
        V::LeftRight => "=>",
        V::RightLeft => "<=",
        V::Default { r#gen: false } => ".",
        V::Default { r#gen: true } => ". gen",
        _ => "",
    }
}

/// `EMatchTheoremKind.toAttribute k minIndexable`.
pub fn to_attribute(k: &EMatchTheoremKind, min_indexable: bool) -> String {
    if matches!(k.view(), EMatchTheoremKindView::User) {
        "[grind]".to_string()
    } else if min_indexable {
        format!("[grind! {}]", to_attribute_core(k))
    } else {
        format!("[grind {}]", to_attribute_core(k))
    }
}

/// `EMatchTheoremKind.explainFailure k` (private).
fn explain_failure(k: &EMatchTheoremKind) -> Res<&'static str> {
    use EMatchTheoremKindView as V;
    Ok(match k.view() {
        V::EqLhs { .. } => {
            "failed to find pattern in the left-hand side of the theorem's conclusion"
        }
        V::EqRhs { .. } => {
            "failed to find pattern in the right-hand side of the theorem's conclusion"
        }
        V::EqBwd => "failed to use theorem's conclusion as a pattern",
        V::Fwd => "failed to find patterns in the antecedents of the theorem",
        V::Bwd { .. } => "failed to find patterns in the theorem's conclusion",
        V::LeftRight => "failed to find patterns searching from left to right",
        V::RightLeft => "failed to find patterns searching from right to left",
        V::Default { .. } => "failed to find patterns",
        // `.eqBoth _ => unreachable!` (a macro), then `.user => unreachable!`: two positions
        V::EqBoth { .. } => {
            return crate::grind::handles::panic_m(
                "PANIC at Lean.Meta.Grind.EMatchTheoremKind.explainFailure Lean.Meta.Tactic.Grind.EMatchTheorem:329:18: unreachable code has been reached",
            );
        }
        _ => {
            return crate::grind::handles::panic_m(
                "PANIC at Lean.Meta.Grind.EMatchTheoremKind.explainFailure Lean.Meta.Tactic.Grind.EMatchTheorem:336:18: unreachable code has been reached",
            );
        }
    })
}

/// `EMatchTheoremKind.isEqLhs k`.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatchTheoremKind.isEqLhs", boxed)]
pub fn is_eq_lhs(k: &EMatchTheoremKind) -> bool {
    matches!(k.view(), EMatchTheoremKindView::EqLhs { .. })
}

/// `EMatchTheoremKind.isDefault k`.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatchTheoremKind.isDefault", boxed)]
pub fn is_default(k: &EMatchTheoremKind) -> bool {
    matches!(k.view(), EMatchTheoremKindView::Default { .. })
}

/// `mkEMatchTheoremForDecl declName thmKind prios showInfo minIndexable`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchTheoremForDecl", boxed)]
pub fn mk_ematch_theorem_for_decl(
    m: &mut MetaM<'_>,
    decl_name: Name,
    thm_kind: EMatchTheoremKind,
    prios: SymbolPriorities,
    show_info: bool,
    min_indexable: bool,
) -> Res<EMatchTheorem> {
    let proof = get_proof_for(m, &decl_name)?;
    let r = crate::grind::emt_collect::mk_ematch_theorem_with_kind_q(
        m,
        Origin::decl(decl_name.clone()),
        LArray::new(),
        proof,
        thm_kind.clone(),
        prios,
        true,
        show_info,
        min_indexable,
    )?;
    match r.get() {
        Some(t) => Ok(t.clone()),
        None => {
            let attr = to_attribute(&thm_kind, min_indexable);
            let why = explain_failure(&thm_kind)?;
            crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "`@",
                    attr.as_str(),
                    " theorem ",
                    crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                    "` ",
                    why,
                    ", consider using different options or the `grind_pattern` command"
                ),
            )
        }
    }
}

/// `mkEMatchEqTheoremsForDef? declName showInfo`: the equation theorems of a definition.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchEqTheoremsForDef?", boxed)]
pub fn mk_ematch_eq_theorems_for_def_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    show_info: bool,
) -> Res<LOption<LArray<EMatchTheorem>>> {
    let Some(eqns) = crate::meta::eqns::exports::get_eqns_for_q(m, decl_name)?
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let mut out = Vec::with_capacity(eqns.len());
    for eqn in eqns.iter() {
        out.push(mk_ematch_eq_theorem(
            m,
            eqn.clone(),
            true,
            true,
            false,
            show_info,
        )?);
    }
    Ok(LOption::some(LArray::from_vec(out)))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `splitWhileForbidden`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.splitWhileForbidden")]
pub fn entry_split_while_forbidden(pat: Expr) -> List<Expr> {
    List::from_vec(split_while_forbidden(&pat))
}

/// `toAttributeCore`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatchTheoremKind.toAttributeCore", boxed)]
pub fn entry_to_attribute_core(k: &EMatchTheoremKind) -> LString {
    LString::new(to_attribute_core(k))
}

/// `toAttribute`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.EMatchTheoremKind.toAttribute", boxed)]
pub fn entry_to_attribute(k: &EMatchTheoremKind, min_indexable: bool) -> LString {
    LString::new(&to_attribute(k, min_indexable))
}

/// `explainFailure`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.EMatchTheoremKind.explainFailure",
    boxed
)]
pub fn entry_explain_failure(k: &EMatchTheoremKind) -> LString {
    // not a Lean exception: pure, its error a `panic!`'s default.
    LString::new(explain_failure(k).unwrap_or(""))
}

/// `inferEMatchProofType`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.inferEMatchProofType",
    boxed
)]
pub fn entry_infer_ematch_proof_type(m: &mut MetaM<'_>, proof: Expr, r#gen: bool) -> Res<Expr> {
    infer_ematch_proof_type(m, &proof, r#gen)
}

/// `getProofFor`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.getProofFor",
    boxed
)]
pub fn entry_get_proof_for(m: &mut MetaM<'_>, decl_name: Name) -> Res<Expr> {
    get_proof_for(m, &decl_name)
}

/// `preprocessMatchCongrEqType`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.preprocessMatchCongrEqType",
    boxed
)]
pub fn entry_preprocess_match_congr_eq_type(m: &mut MetaM<'_>, ty: Expr) -> Res<Expr> {
    preprocess_match_congr_eq_type(m, ty)
}

crate::name! {
    GEN_PATTERN = "Lean.Grind.genPattern",
}

/// `detectGeneralizedPatterns? type` (private): the hypotheses `h : x = e` (or `HEq x e`) of
/// `type` whose `x` is one of its own variables not in `e` become `Grind.genPattern`
/// (`genHEqPattern`) markers on `x` in the conclusion; `type` itself when none applies.
pub fn detect_generalized_patterns_q(m: &mut MetaM<'_>, ty: Expr) -> Res<Expr> {
    use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, GEN_PATTERN.get(), false)?;
    let ty0 = ty.clone();
    m.forall_telescope_reducing(ty, false, false, |m, hs, result_type| {
        // `isTarget? lhs rhs s`.
        let is_target = |lhs: &Expr,
                         rhs: &Expr,
                         s: &FVarSubst|
         -> Option<(lean_types::lean::expr::FVarId, Expr)> {
            let lean_types::lean::expr::ExprView::Fvar { fvar_id } = lhs.view() else {
                return None;
            };
            if !hs.iter().any(|h| slean_leanobj::expr_eq::expr_eqv(h, lhs)) {
                return None;
            }
            if crate::data::vocab::expr2::contains_fvar(rhs, fvar_id) {
                return None;
            }
            if crate::meta::meta_tactic::fvar_subst::exports::contains(s, fvar_id) {
                return None;
            }
            Some((
                fvar_id.clone(),
                crate::meta::meta_tactic::fvar_subst::exports::apply(s.clone(), rhs),
            ))
        };
        // `{}`: the empty association list.
        let mut s = FVarSubst::from_obj(lean_obj::Obj::boxed(0));
        for h in hs {
            let h_ty = m.infer_type(h.clone())?;
            let (f, args) = spine(&crate::meta::offset::instantiate_mvars_if_mvar_app(
                m, &h_ty,
            ));
            if let Some(a) = app_of(&f, &args, EQ.get(), 3) {
                let (alpha, lhs, rhs) = (a[0].clone(), a[1].clone(), a[2].clone());
                let Some((fvar_id, rhs)) = is_target(&lhs, &rhs, &s) else {
                    continue;
                };
                let p = crate::grind::e_match_theorem::mk_gen_pattern(
                    const_levels(&f),
                    alpha,
                    h.clone(),
                    lhs,
                    rhs,
                );
                s = crate::meta::meta_tactic::fvar_subst::exports::insert(s, fvar_id, p);
            } else if let Some(a) = app_of(&f, &args, HEQ.get(), 4) {
                let (alpha, lhs, beta, rhs) =
                    (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
                let Some((fvar_id, rhs)) = is_target(&lhs, &rhs, &s) else {
                    continue;
                };
                let p = crate::grind::e_match_theorem::mk_gen_heq_pattern(
                    const_levels(&f),
                    alpha,
                    beta,
                    h.clone(),
                    lhs,
                    rhs,
                );
                s = crate::meta::meta_tactic::fvar_subst::exports::insert(s, fvar_id, p);
            }
        }
        if crate::meta::meta_tactic::fvar_subst::exports::is_empty(&s) {
            return Ok(ty0);
        }
        let result_type2 = crate::meta::meta_tactic::fvar_subst::exports::apply(s, &result_type);
        if slean_leanobj::expr_eq::expr_eqv(&result_type2, &result_type) {
            return Ok(ty0);
        }
        crate::meta::binding::mk_forall_fvars(
            m,
            &LArray::from_vec(hs.to_vec()),
            result_type2,
            false,
            true,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

/// `detectGeneralizedPatterns?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.detectGeneralizedPatterns?",
    boxed
)]
pub fn entry_detect_generalized_patterns_q(m: &mut MetaM<'_>, ty: Expr) -> Res<Expr> {
    detect_generalized_patterns_q(m, ty)
}
