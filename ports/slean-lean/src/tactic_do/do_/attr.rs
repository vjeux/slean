//! `Lean.Elab.Tactic.Do.Attr` (`Lean/Elab/Tactic/Do/Attr.lean`): the `@[spec]` databases of the
//! legacy `mvcgen` (`Lean.Elab.Tactic.Do.SpecAttr`) and of `vcgen`
//! (`Lean.Elab.Tactic.VCGen.SpecAttr`): spec proofs, their instantiation, and the spec theorems
//! built from `Triple`s, `pre ⊑ wp …` entailments and equations.
//!
//! The module's computed constants are Rust too (`simpSPredConfig`, the priorities, the
//! hand-written instances; both `mkSpecExt` descriptors are generated constants over the lambdas
//! ported here), so its initializer has no gap left (`abi-gen --init-gaps`).

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::conjunctive_pre::{is_conjunctive_in_posts, match_expr};
use crate::tactic_do::util::{
    get_app_args, get_app_fn, is_app_of_arity, is_const_of, mk_app_n, name_eq,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::declaration::ConstantValApi;
use lean_types::lean::elab::tactic::r#do::attr::{
    DoSpecAttrSpecProof, DoSpecAttrSpecProofApi, DoSpecAttrSpecProofView, DoSpecAttrSpecTheorem,
    DoSpecAttrSpecTheoremApi, SpecTheoremKind, SpecTheoremKindApi, VCGenSpecAttrSpecProof,
    VCGenSpecAttrSpecProofApi, VCGenSpecAttrSpecProofView, VCGenSpecAttrSpecTheorem,
    VCGenSpecAttrSpecTheoremApi,
};
use lean_types::lean::elab::tactic::r#do::attr::{
    DoSpecAttrSpecTheorems, DoSpecAttrSpecTheoremsApi, VCGenSpecAttrSpecTheorems,
    VCGenSpecAttrSpecTheoremsApi,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, FVarIdApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::lean::meta::sym::pattern::{Pattern, PatternApi};
use lean_types::lean::meta::sym::sym_m::{ProofInstArgInfoApi, ProofInstInfo, ProofInstInfoApi};
use lean_types::lean::meta::tactic::simp::simp_theorems::{Origin, OriginView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};

tactic_do_name! {
    TRIPLE = "Std.WP.Triple",
    TRIPLE_LE_WP = "Std.WP.Triple.le_wp",
    WP = "Std.WP.WP.wp",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    EQ = "Eq",
    X = "x",
    SYM_PRUNE = "_sym_prune",
    TRACE_SPEC_ATTR = "Elab.Tactic.Do.specAttr",
}

// ---------------------------------------------------------------------------------------------
// `Lean.Elab.Tactic.Do.SpecAttr`

/// `SpecProof.key proof` (`Lean.Elab.Tactic.Do.SpecAttr`): a unique identifier of the origin.
pub fn do_spec_proof_key(p: &DoSpecAttrSpecProof) -> Name {
    match p.view() {
        DoSpecAttrSpecProofView::Global { decl_name } => decl_name.clone(),
        DoSpecAttrSpecProofView::Local { fvar_id } => fvar_id.name().clone(),
        DoSpecAttrSpecProofView::Stx { id, .. } => id.clone(),
        _ => unreachable!(),
    }
}

/// `SpecProof.ofOrigin o` (`Lean.Elab.Tactic.Do.SpecAttr`).
pub fn do_spec_proof_of_origin(o: &Origin) -> Option<DoSpecAttrSpecProof> {
    match o.view() {
        OriginView::Decl { decl_name, .. } => Some(DoSpecAttrSpecProof::global(decl_name.clone())),
        OriginView::Fvar { fvar_id } => Some(DoSpecAttrSpecProof::local(fvar_id.clone())),
        _ => None,
    }
}

/// `(← getAsyncConstInfo declName).toConstantVal`.
pub fn async_constant_val(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> MetaResult<lean_types::lean::declaration::ConstantVal> {
    let c = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    Ok(crate::env::environment::aci_to_constant_val(c))
}

/// `mkConst declName (levelParams.map mkLevelParam)`.
fn mk_const_level_params(decl_name: &Name, level_params: &List<Name>) -> Expr {
    let us: Vec<Level> = level_params
        .iter()
        .map(|n| Level::param(n.clone()))
        .collect();
    Expr::r#const(decl_name.clone(), List::from_vec(us))
}

/// `SpecProof.getProof proof` (`Lean.Elab.Tactic.Do.SpecAttr`): the proof's level parameters
/// and the proof term.
pub fn do_spec_proof_get_proof(
    m: &mut MetaM<'_>,
    p: &DoSpecAttrSpecProof,
) -> MetaResult<(List<Name>, Expr)> {
    match p.view() {
        DoSpecAttrSpecProofView::Stx { proof, .. } => Ok((List::nil(), proof.clone())),
        DoSpecAttrSpecProofView::Local { fvar_id } => {
            Ok((List::nil(), Expr::fvar(fvar_id.clone())))
        }
        DoSpecAttrSpecProofView::Global { decl_name } => {
            let info = async_constant_val(m, decl_name)?;
            let lps = info.level_params().clone();
            let e = mk_const_level_params(decl_name, &lps);
            Ok((lps, e))
        }
        _ => unreachable!(),
    }
}

/// What `SpecProof.instantiate` returns: the new metavariables, their binder infos, the
/// instantiated proof and its type.
pub type Instantiated = (Vec<Expr>, Vec<BinderInfo>, Expr, Expr);

/// The shared body of both `SpecProof.instantiate`s, from the proof term.
fn instantiate_proof(m: &mut MetaM<'_>, prf: Expr) -> MetaResult<Instantiated> {
    let ty = m.infer_type(prf.clone())?;
    let ty = m.instantiate_mvars(ty);
    let (xs, bs, ty) = calls::forall_meta_telescope(m, ty)?;
    let prf = crate::tactic_do::util::beta(prf, &xs);
    Ok((xs, bs, prf, ty))
}

/// `SpecProof.instantiate proof` (`Lean.Elab.Tactic.Do.SpecAttr`).
pub fn do_spec_proof_instantiate(
    m: &mut MetaM<'_>,
    p: &DoSpecAttrSpecProof,
) -> MetaResult<Instantiated> {
    let prf = match p.view() {
        DoSpecAttrSpecProofView::Global { decl_name } => {
            calls::mk_const_with_fresh_mvar_levels(m, decl_name.clone())?
        }
        DoSpecAttrSpecProofView::Local { fvar_id } => Expr::fvar(fvar_id.clone()),
        DoSpecAttrSpecProofView::Stx { proof, .. } => proof.clone(),
        _ => unreachable!(),
    };
    // We instantiate here deeply specifically for local hypotheses, the type of which
    // may contain MVars at multiple levels.
    instantiate_proof(m, prf)
}

/// `countBVarDependentMVars xs e`: the equations whose one side is an `xs` metavariable
/// application and whose other side has loose bound variables.
pub fn count_bvar_dependent_mvars(m: &mut MetaM<'_>, xs: &[Expr], e: &Expr) -> MetaResult<usize> {
    count_bvar_dependent_mvars_go(m, xs, e)
}

/// `countBVarDependentMVars.go e`.
fn count_bvar_dependent_mvars_go(m: &mut MetaM<'_>, xs: &[Expr], e: &Expr) -> MetaResult<usize> {
    use lean_types::prelude::*;
    if !e.has_expr_mvar() {
        return Ok(0);
    }
    match e.view() {
        ExprView::App { r#fn, arg } => {
            if let Some((_, lhs, rhs)) = calls::eq_q(e) {
                let l = get_app_fn_prime(&lhs);
                let r = get_app_fn_prime(&rhs);
                let contains = |x: &Expr| xs.iter().any(|y| calls::expr_eqv(x, y));
                if matches!(l.view(), ExprView::Mvar { .. })
                    && crate::data::vocab::expr::has_loose_bvars(&rhs)
                    && contains(&l)
                {
                    return Ok(1);
                }
                if matches!(r.view(), ExprView::Mvar { .. })
                    && crate::data::vocab::expr::has_loose_bvars(&lhs)
                    && contains(&r)
                {
                    return Ok(1);
                }
                return Ok(count_bvar_dependent_mvars_go(m, xs, &lhs)?
                    + count_bvar_dependent_mvars_go(m, xs, &rhs)?);
            }
            Ok(count_bvar_dependent_mvars_go(m, xs, r#fn)?
                + count_bvar_dependent_mvars_go(m, xs, arg)?)
        }
        ExprView::Mdata { expr, .. } => count_bvar_dependent_mvars_go(m, xs, expr),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => Ok(count_bvar_dependent_mvars_go(m, xs, binder_type)?
            + count_bvar_dependent_mvars_go(m, xs, body)?),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => Ok(count_bvar_dependent_mvars_go(m, xs, r#type)?
            + count_bvar_dependent_mvars_go(m, xs, value)?
            + count_bvar_dependent_mvars_go(m, xs, body)?),
        ExprView::Proj { r#struct, .. } => count_bvar_dependent_mvars_go(m, xs, r#struct),
        _ => Ok(0),
    }
}

/// `e.getAppFn'`: the head, looking through `mdata`.
fn get_app_fn_prime(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return e.clone(),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `Lean.Elab.Tactic.VCGen.SpecAttr`

/// `SpecProof.key proof` (`Lean.Elab.Tactic.VCGen.SpecAttr`).
pub fn spec_proof_key(p: &VCGenSpecAttrSpecProof) -> Name {
    match p.view() {
        VCGenSpecAttrSpecProofView::Global { decl_name } => decl_name.clone(),
        VCGenSpecAttrSpecProofView::Local { fvar_id } => fvar_id.name().clone(),
        VCGenSpecAttrSpecProofView::Stx { id, .. } => id.clone(),
        _ => unreachable!(),
    }
}

/// `SpecProof.ofOrigin o` (`Lean.Elab.Tactic.VCGen.SpecAttr`).
pub fn spec_proof_of_origin(o: &Origin) -> Option<VCGenSpecAttrSpecProof> {
    match o.view() {
        OriginView::Decl { decl_name, .. } => {
            Some(VCGenSpecAttrSpecProof::global(decl_name.clone()))
        }
        OriginView::Fvar { fvar_id } => Some(VCGenSpecAttrSpecProof::local(fvar_id.clone())),
        _ => None,
    }
}

/// `SpecProof.getProof proof` (`Lean.Elab.Tactic.VCGen.SpecAttr`).
pub fn spec_proof_get_proof(
    m: &mut MetaM<'_>,
    p: &VCGenSpecAttrSpecProof,
) -> MetaResult<(List<Name>, Expr)> {
    match p.view() {
        VCGenSpecAttrSpecProofView::Stx { proof, .. } => Ok((List::nil(), proof.clone())),
        VCGenSpecAttrSpecProofView::Local { fvar_id } => {
            Ok((List::nil(), Expr::fvar(fvar_id.clone())))
        }
        VCGenSpecAttrSpecProofView::Global { decl_name } => {
            let info = async_constant_val(m, decl_name)?;
            let lps = info.level_params().clone();
            let e = mk_const_level_params(decl_name, &lps);
            Ok((lps, e))
        }
        _ => unreachable!(),
    }
}

/// `tripleToWpProof? proof type`: the proof normalized to a `pre ⊑ wp …` conclusion, with its
/// type; `none` when `type` is neither a `Triple` nor such an entailment.
pub fn triple_to_wp_proof_q(
    m: &mut MetaM<'_>,
    proof: &Expr,
    ty: &Expr,
) -> MetaResult<Option<(Expr, Expr)>> {
    let ty = m.whnf_r(ty.clone())?;
    if is_app_of_arity(&ty, TRIPLE.get(), 11) {
        let lvls = crate::tactic_do::util::const_levels(get_app_fn(&ty));
        let mut args = get_app_args(&ty);
        args.push(proof.clone());
        let proof = mk_app_n(Expr::r#const(TRIPLE_LE_WP.get().clone(), lvls), &args);
        let ty = m.infer_type(proof.clone())?;
        let ty = m.instantiate_mvars(ty);
        Ok(Some((proof, ty)))
    } else if is_app_of_arity(&ty, PARTIAL_ORDER_REL.get(), 4) {
        Ok(Some((proof.clone(), ty)))
    } else {
        Ok(None)
    }
}

/// `SpecProof.instantiate proof` (`Lean.Elab.Tactic.VCGen.SpecAttr`).
pub fn spec_proof_instantiate(
    m: &mut MetaM<'_>,
    p: &VCGenSpecAttrSpecProof,
) -> MetaResult<Instantiated> {
    let prf = match p.view() {
        VCGenSpecAttrSpecProofView::Global { decl_name } => {
            calls::mk_const_with_fresh_mvar_levels(m, decl_name.clone())?
        }
        VCGenSpecAttrSpecProofView::Local { fvar_id } => Expr::fvar(fvar_id.clone()),
        VCGenSpecAttrSpecProofView::Stx { proof, .. } => proof.clone(),
        _ => unreachable!(),
    };
    instantiate_proof(m, prf)
}

/// `eraseUnusedVarsFromPattern p`: the pattern without the variables its expression does not
/// depend on (transitively through the kept variables' types), renumbered.
pub fn erase_unused_vars_from_pattern(p: &Pattern) -> Pattern {
    let var_types: Vec<Expr> = p.var_types().iter().cloned().collect();
    let n = var_types.len();
    let pattern = p.pattern();
    let mut used = vec![false; n];
    for (j, u) in used.iter_mut().enumerate() {
        if calls::has_loose_bvar(pattern, n - 1 - j) {
            *u = true;
        }
    }
    // A variable's type may reference earlier variables, so propagate top-down: when a kept
    // variable is reached, mark every variable occurring in its type as kept too.
    for j in 0..n {
        let i = n - 1 - j;
        if used[i] {
            for k in 0..i {
                if calls::has_loose_bvar(&var_types[i], i - 1 - k) {
                    used[k] = true;
                }
            }
        }
    }
    if used.iter().all(|u| *u) {
        return p.clone();
    }
    let kept: Vec<usize> = (0..n).filter(|i| used[*i]).collect();
    // Rebuild the telescope via fvar placeholders to avoid manual de Bruijn arithmetic.
    let fvars: Vec<Expr> = (0..n)
        .map(|i| {
            Expr::fvar(FVarId::mk(Name::num(
                SYM_PRUNE.get().clone(),
                Nat::small(i),
            )))
        })
        .collect();
    let kept_fvars: Vec<Expr> = kept.iter().map(|i| fvars[*i].clone()).collect();
    let new_pattern = calls::abstract_(
        &slean_leanobj::instantiate::instantiate_rev(pattern, &LArray::from_vec(fvars.clone())),
        &kept_fvars,
    );
    let new_var_types: Vec<Expr> = kept
        .iter()
        .enumerate()
        .map(|(k, i)| {
            calls::abstract_(
                &slean_leanobj::instantiate::instantiate_rev(
                    &var_types[*i],
                    &LArray::from_vec(fvars[..*i].to_vec()),
                ),
                &kept_fvars[..k],
            )
        })
        .collect();
    // `varInfos?`/`checkTypeMask?` are parallel to `varTypes`.
    let new_var_infos = p.var_infos_q().get().and_then(|infos| {
        let args_info = infos.args_info();
        let kept_info: Vec<_> = kept
            .iter()
            .map(|i| args_info.get(*i).cloned().expect("argsInfo[i]!"))
            .collect();
        kept_info
            .iter()
            .any(|a| a.is_proof() || a.is_instance())
            .then(|| ProofInstInfo::mk(LArray::from_vec(kept_info.clone())))
    });
    let new_check_type_mask = p.check_type_mask_q().get().and_then(|mask| {
        let new_mask: Vec<Boxed<bool>> = kept
            .iter()
            .map(|i| mask.get(*i).cloned().expect("mask[i]!"))
            .collect();
        if new_mask.iter().all(|b| !b.get()) {
            None
        } else {
            Some(LArray::from_vec(new_mask))
        }
    });
    p.clone()
        .with_var_types(LArray::from_vec(new_var_types))
        .with_pattern(new_pattern)
        .with_var_infos_q(LOption::from_option(new_var_infos))
        .with_check_type_mask_q(LOption::from_option(new_check_type_mask))
}

/// `progArgIdx? declName`: the index of the parameter `x` (the program) in `declName`'s
/// signature.
pub fn prog_arg_idx_q(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Option<usize>> {
    let ty = async_constant_val(m, decl_name)?.r#type().clone();
    m.forall_telescope(ty, false, |m, xs, _| {
        for (i, x) in xs.iter().enumerate() {
            let d = m.get_fvar_local_decl(x)?;
            if name_eq(local_decl_user_name(&d), X.get()) {
                return Ok(Some(i));
            }
        }
        Ok(None)
    })
}

fn local_decl_user_name(d: &lean_types::lean::local_context::LocalDecl) -> &Name {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name
        }
        _ => unreachable!(),
    }
}

/// `match_expr` in a `do` block: `e` with its head metavariable instantiated, then matched.
fn match_expr_meta(m: &mut MetaM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    match_expr(&e, c, n)
}

/// `selectProg type`: the program a spec conclusion is keyed on, or `none` for a non-spec shape.
pub fn select_prog(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<Expr>> {
    if is_const_of(get_app_fn(ty), TRIPLE.get()) {
        let Some(idx) = prog_arg_idx_q(m, TRIPLE.get())? else {
            return Ok(None);
        };
        return Ok(get_app_args(ty).get(idx).cloned());
    }
    if let Some(args) = match_expr_meta(m, ty, PARTIAL_ORDER_REL.get(), 4) {
        let rhs = &args[3];
        if is_const_of(get_app_fn(rhs), WP.get()) {
            let Some(idx) = prog_arg_idx_q(m, WP.get())? else {
                return Ok(None);
            };
            return Ok(get_app_args(rhs).get(idx).cloned());
        }
        return Ok(None);
    }
    Ok(None)
}

/// `mkSpecPatternFromExpr expr levelParams`: the pattern keyed on the program `selectProg`
/// picks, its unused variables erased.
pub fn mk_spec_pattern_from_expr(
    m: &mut MetaM<'_>,
    expr: &Expr,
    level_params: &List<Name>,
) -> MetaResult<Pattern> {
    let (pattern, ()) = crate::sym::pattern::mk_pattern_from_expr_with_key(
        m,
        expr,
        level_params,
        |m, ty| {
            let Some(prog) = select_prog(m, ty)? else {
                return throw_error(
                    m,
                    m!(
                        "unexpected kind of spec theorem; expected `Triple` or `⊑ wp`",
                        crate::core::rt::message::indent_expr(ty)
                    ),
                );
            };
            Ok((prog, ()))
        },
        false,
    )?;
    Ok(erase_unused_vars_from_pattern(&pattern))
}

/// `mkSpecTheorem type proof prio`: the spec theorem of a `Triple` or `⊑ wp` proof, or `none`.
fn mk_spec_theorem(
    m: &mut MetaM<'_>,
    ty: &Expr,
    proof: VCGenSpecAttrSpecProof,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    let (level_params, expr) = spec_proof_get_proof(m, &proof)?;
    let ty = m.instantiate_mvars(ty.clone());
    let (binders, _, ty) = calls::forall_meta_telescope(m, ty)?;
    // Reduce reducible abbreviations so a proof whose type is an abbreviation like
    // `abbrev s := ⦃P⦄ prog ⦃Q⦄` is recognized as a triple spec.
    let ty = m.whnf_r(ty)?;
    if select_prog(m, &ty)?.is_none() {
        return Ok(None);
    }
    let pattern = mk_spec_pattern_from_expr(m, &expr, &level_params)?;
    let conjunctive_pre = is_conjunctive_in_posts(m, &ty, &binders)?;
    Ok(Some(VCGenSpecAttrSpecTheorem::mk(
        pattern,
        proof,
        SpecTheoremKind::triple(),
        conjunctive_pre,
        prio.clone(),
    )))
}

/// `mkSpecTheoremFromConst declName prio`.
pub fn mk_spec_theorem_from_const(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    let info = async_constant_val(m, decl_name)?;
    let ty = info.r#type().clone();
    mk_spec_theorem(
        m,
        &ty,
        VCGenSpecAttrSpecProof::global(decl_name.clone()),
        prio,
    )
}

/// `mkSpecTheoremFromLocal fvar prio`.
pub fn mk_spec_theorem_from_local(
    m: &mut MetaM<'_>,
    fvar: &FVarId,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    let decl = crate::data::vocab::local_context::find_q(m.lctx().clone(), fvar.clone());
    let Some(decl) = decl.get().cloned() else {
        return throw_error(
            m,
            m!(
                "invalid 'spec', local declaration ",
                fvar.name(),
                " not found"
            ),
        );
    };
    let ty = crate::meta::basic::LocalDeclExt::type_(&decl).clone();
    mk_spec_theorem(m, &ty, VCGenSpecAttrSpecProof::local(fvar.clone()), prio)
}

/// `mkSpecTheoremFromStx ref proof prio`.
pub fn mk_spec_theorem_from_stx(
    m: &mut MetaM<'_>,
    r: &Syntax,
    proof: &Expr,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    let ty = m.infer_type(proof.clone())?;
    let id = m.mk_fresh_id();
    mk_spec_theorem(
        m,
        &ty,
        VCGenSpecAttrSpecProof::stx(id, r.clone(), proof.clone()),
        prio,
    )
}

/// `etaExpandEqPattern pattern eqTy`: a function-level equation's pattern applied to the
/// leading `∀` domains of `eqTy`, and their number.
fn eta_expand_eq_pattern(pattern: &Pattern, eq_ty: &Expr) -> (Pattern, usize) {
    if !matches!(eq_ty.view(), ExprView::ForallE { .. }) {
        return (pattern.clone(), 0);
    }
    let extra_domains = collect_domains(eq_ty, Vec::new());
    let k = extra_domains.len();
    let lifted =
        slean_leanobj::loose_bvars::lift(pattern.pattern(), &Nat::small(0), &Nat::small(k));
    let new_bvars: Vec<Expr> = (0..k).map(|i| Expr::bvar(Nat::small(k - 1 - i))).collect();
    let new_pattern_expr = mk_app_n(lifted, &new_bvars);
    let mut var_types: Vec<Expr> = pattern.var_types().iter().cloned().collect();
    var_types.extend(extra_domains);
    let new_pattern = pattern
        .clone()
        .with_var_types(LArray::from_vec(var_types))
        .with_pattern(new_pattern_expr)
        .with_var_infos_q(LOption::none())
        .with_check_type_mask_q(LOption::none());
    (new_pattern, k)
}

/// `etaExpandEqPattern.collectDomains ty acc`.
fn collect_domains(ty: &Expr, mut acc: Vec<Expr>) -> Vec<Expr> {
    let mut ty = ty;
    while let ExprView::ForallE {
        binder_type, body, ..
    } = ty.view()
    {
        acc.push(binder_type.clone());
        ty = body;
    }
    acc
}

/// `hasOverlapHypothesis e`: whether some hypothesis of the equation type is an overlap
/// hypothesis.
fn has_overlap_hypothesis(e: &Expr) -> bool {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            crate::simp::rewrite::exports::is_eqn_thm_hypothesis(binder_type)
                || has_overlap_hypothesis(body)
        }
        _ => false,
    }
}

/// The key of an equation: its left-hand side, with the equation's type and right-hand side.
fn eq_key(m: &mut MetaM<'_>, body: &Expr) -> MetaResult<(Expr, (Expr, Expr))> {
    // `let_expr` (unlike `match_expr`) does not instantiate a metavariable head first.
    let Some(args) = match_expr(body, EQ.get(), 3) else {
        return throw_error(
            m,
            m!(
                "conclusion is not an equality",
                crate::core::rt::message::indent_expr(body)
            ),
        );
    };
    Ok((args[1].clone(), (args[0].clone(), args[2].clone())))
}

/// `mkSpecTheoremFromSimpDecl? declName prio`: the simp spec of an equation, keyed on its
/// left-hand side; `none` for a no-op equation.
pub fn mk_spec_theorem_from_simp_decl_q(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    // The RHS of an unfold equation is the whole program. Zeta-reducing it copies each join point
    // `have __do_jp := …` into all its jumps.
    let (pattern, (eq_ty, rhs)) =
        crate::sym::pattern::mk_pattern_from_decl_with_key(m, decl_name, eq_key, true)?;
    // Skip no-op equations whose preprocessed LHS key is syntactically the RHS.
    if calls::expr_eqv(pattern.pattern(), &rhs) {
        return Ok(None);
    }
    let (pattern, eta_args) = eta_expand_eq_pattern(&pattern, &eq_ty);
    Ok(Some(VCGenSpecAttrSpecTheorem::mk(
        pattern,
        VCGenSpecAttrSpecProof::global(decl_name.clone()),
        SpecTheoremKind::simp(Nat::small(eta_args)),
        true,
        prio.clone(),
    )))
}

/// `mkSpecTheoremFromSimpExpr? ref proof levelParams prio`.
pub fn mk_spec_theorem_from_simp_expr_q(
    m: &mut MetaM<'_>,
    r: &Syntax,
    proof: &Expr,
    level_params: &List<Name>,
    prio: &Nat,
) -> MetaResult<Option<VCGenSpecAttrSpecTheorem>> {
    let (pattern, (eq_ty, rhs)) =
        crate::sym::pattern::mk_pattern_from_expr_with_key(m, proof, level_params, eq_key, true)?;
    if calls::expr_eqv(pattern.pattern(), &rhs) {
        return Ok(None);
    }
    let (pattern, eta_args) = eta_expand_eq_pattern(&pattern, &eq_ty);
    let id = m.mk_fresh_id();
    Ok(Some(VCGenSpecAttrSpecTheorem::mk(
        pattern,
        VCGenSpecAttrSpecProof::stx(id, r.clone(), proof.clone()),
        SpecTheoremKind::simp(Nat::small(eta_args)),
        true,
        prio.clone(),
    )))
}

// ---------------------------------------------------------------------------------------------
// `Lean.Elab.Tactic.Do.SpecAttr`: the legacy `mvcgen`'s spec theorems (`open Std.Do`).

crate::tactic_do_name! {
    DO_TRIPLE = "Std.Do.Triple",
    DO_POST_SHAPE_ARGS = "Std.Do.PostShape.args",
}

/// `let_expr c@f a₁ … aₙ := e`: the head constant `c` and the arguments (annotations cleaned
/// up at each application, as the compiled matcher does).
fn match_expr_head(e: &Expr, c: &Name, n: usize) -> Option<(Expr, Vec<Expr>)> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (f, a) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(a);
        e = crate::data::vocab::expr2::cleanup_annotations(f);
    }
    if !matches!(e.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c)) {
        return None;
    }
    args.reverse();
    Some((e, args))
}

/// `mkSpecTheorem type proof prio` (Do.SpecAttr, private): the `DiscrTree` keys of the triple's
/// program and the number of state arguments to eta-expand.
fn do_mk_spec_theorem(
    m: &mut MetaM<'_>,
    ty: &Expr,
    proof: DoSpecAttrSpecProof,
    prio: &Nat,
) -> MetaResult<DoSpecAttrSpecTheorem> {
    use lean_types::lean::meta::basic::ConfigWithKeyApi;
    // cf. mkSimpTheoremCore
    let ty = m.instantiate_mvars(ty.clone());
    if !calls::is_prop(m, ty.clone())? {
        return throw_error(
            m,
            m!(
                "invalid 'spec', proposition expected",
                crate::data::vocab::message_format::indent_expr_port(ty)
            ),
        );
    }
    m.with_new_mctx_depth(false, |m| {
        let simp_cfg =
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
                .get()
                .config()
                .clone();
        let (xs, _, ty) = crate::tactic_do::util::with_config(
            m,
            |_| simp_cfg,
            |m| calls::forall_meta_telescope_reducing(m, ty, None),
        )?;
        let ty = m.whnf_r(ty)?;
        let Some((c, args)) = match_expr_head(&ty, DO_TRIPLE.get(), 7) else {
            return throw_error(
                m,
                m!(
                    "unexpected kind of spec theorem; not a triple",
                    crate::data::vocab::message_format::indent_expr_port(ty)
                ),
            );
        };
        let (ps, prog, p) = (&args[1], &args[4], &args[5]);
        let keys = crate::meta::discr_tree::main::exports::mk_path(m, prog.clone(), false)?;
        // beta potential of `P` describes how many times we want to `mintro ∀s`, that is,
        // *eta*-expand the goal.
        let u = crate::tactic_do::util::first_level(&crate::tactic_do::util::const_levels(&c));
        let σs = Expr::app(
            crate::tactic_do::util::mk_const1(DO_POST_SHAPE_ARGS.get(), &u),
            ps.clone(),
        );
        let eta = compute_m_var_beta_potential_for_s_pred(m, &xs, &σs, p)?;
        let prog2 = calls::mk_forall_fvars(m, &xs, prog.clone())?;
        Ok(DoSpecAttrSpecTheorem::mk(
            keys,
            prog2,
            proof,
            eta,
            prio.clone(),
        ))
    })
}

/// `mkSpecTheoremFromConst declName prio` (Do.SpecAttr).
pub fn do_mk_spec_theorem_from_const(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    prio: &Nat,
) -> MetaResult<DoSpecAttrSpecTheorem> {
    use lean_types::lean::declaration::ConstantValApi;
    // cf. mkSimpTheoremsFromConst
    let cinfo = async_constant_val(m, decl_name)?;
    let us: Vec<lean_types::lean::level::Level> = cinfo
        .level_params()
        .iter()
        .map(|n| lean_types::lean::level::Level::param(n.clone()))
        .collect();
    let val = Expr::r#const(decl_name.clone(), lean_types::List::from_vec(us));
    let ty = m.infer_type(val)?;
    do_mk_spec_theorem(m, &ty, DoSpecAttrSpecProof::global(decl_name.clone()), prio)
}

/// `mkSpecTheoremFromLocal fvar prio` (Do.SpecAttr).
pub fn do_mk_spec_theorem_from_local(
    m: &mut MetaM<'_>,
    fvar: &FVarId,
    prio: &Nat,
) -> MetaResult<DoSpecAttrSpecTheorem> {
    let decl = crate::data::vocab::local_context::find_q(m.lctx().clone(), fvar.clone());
    let Some(decl) = decl.get().cloned() else {
        return throw_error(
            m,
            m!(
                "invalid 'spec', local declaration ",
                crate::data::vocab::message::message_of_name(fvar.name().clone()),
                " not found"
            ),
        );
    };
    let ty = crate::meta::basic::LocalDeclExt::type_(&decl).clone();
    do_mk_spec_theorem(m, &ty, DoSpecAttrSpecProof::local(fvar.clone()), prio)
}

/// `mkSpecTheoremFromStx ref proof prio` (Do.SpecAttr).
pub fn do_mk_spec_theorem_from_stx(
    m: &mut MetaM<'_>,
    r: &lean_types::init::prelude::Syntax,
    proof: &Expr,
    prio: &Nat,
) -> MetaResult<DoSpecAttrSpecTheorem> {
    let ty = m.infer_type(proof.clone())?;
    let id = m.mk_fresh_id();
    do_mk_spec_theorem(
        m,
        &ty,
        DoSpecAttrSpecProof::stx(id, r.clone(), proof.clone()),
        prio,
    )
}

/// `isSpecInvariantType env ty`: `ty` is an application of a type tagged
/// `@[spec_invariant_type]`.
pub fn is_spec_invariant_type(
    env: &lean_types::lean::environment::LeanEnvironment,
    ty: &Expr,
) -> bool {
    match get_app_fn(ty).view() {
        ExprView::Const { decl_name, .. } => crate::env::attributes::has_tag(
            crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_INVARIANT_ATTR.get(),
            env.clone(),
            decl_name.clone(),
        ),
        _ => false,
    }
}

/// `ext.getState (← getEnv)` with the extension's own async mode (`ScopedEnvExtension.getState`'s
/// defaults), the default `inst` for an empty state.
fn scoped_ext_get_state<S: lean_obj::Value>(
    c: &mut lean_types::monad::CoreM<'_>,
    inst: &lean_types::init::prelude::Inhabited<S>,
    ext: &lean_obj::Obj,
) -> S {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
    let ext: ScopedEnvExtension<lean_obj::Obj, lean_obj::Obj, S> =
        lean_obj::Value::from_obj(ext.clone());
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let env = c.env();
    crate::env::typed::scoped_ext_get_state(inst, &ext, env, &async_mode, false)
}

/// `getSpecSimpTheorems`: the simp set accumulated by the legacy `@[spec]` attribute.
pub fn get_spec_simp_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
) -> Result<
    lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    lean_types::lean::exception::Exception,
> {
    crate::simp::simp_theorems::exports::simp_extension_get_theorems(
        c,
        crate::lean_globals::lean::elab::tactic::r#do::attr::MVCGEN_SIMP_EXT.get(),
    )
}

/// `SpecExtension.getTheorems ext` (`Lean.Elab.Tactic.Do.SpecAttr`).
pub fn do_spec_extension_get_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
) -> lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems {
    scoped_ext_get_state(
        c,
        crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_INHABITED_SPEC_THEOREMS
            .get(),
        ext,
    )
}

/// `getSpecTheorems` (`Lean.Elab.Tactic.Do.SpecAttr`): the legacy `@[spec]` database.
pub fn do_get_spec_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
) -> lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems {
    do_spec_extension_get_theorems(
        c,
        crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_SPEC_ATTR.get(),
    )
}

/// `SpecExtension.getTheorems ext` (`Lean.Elab.Tactic.VCGen.SpecAttr`).
pub fn spec_extension_get_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
    ext: &lean_obj::Obj,
) -> lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems {
    scoped_ext_get_state(
        c,
        crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_INHABITED_SPEC_THEOREMS_.get(),
        ext,
    )
}

/// `getSpecTheorems` (`Lean.Elab.Tactic.VCGen.SpecAttr`): the `vcgen` `@[spec]` database.
pub fn get_spec_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
) -> lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems {
    spec_extension_get_theorems(
        c,
        crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_SPEC_ATTR_.get(),
    )
}

crate::tactic_do_name! {
    LIST_CONS = "List.cons",
}

/// `computeMVarBetaPotentialForSPred xs σs e`: for `e : SPred σs`, the number of state arguments
/// `e` must be applied to (and simplified) before its metavariables have closed solutions.
pub fn compute_m_var_beta_potential_for_s_pred(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    sigmas: &Expr,
    e: &Expr,
) -> MetaResult<Nat> {
    use lean_types::ProdApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::meta::tactic::simp::types::ResultApi as SimpResultApi;
    m.with_new_mctx_depth(false, |m| {
        let ctx = m.ctx().clone().with_keyed_config(simp_s_pred_config());
        m.with_meta_ctx(&ctx, |m| {
            if xs.is_empty() {
                return Ok(Nat::small(0));
            }
            let sctx = crate::simp::attr::exports::context_mk_default(m)?;
            let mut sigmas = m.whnf_r(sigmas.clone())?;
            let mut e = e.clone();
            let mut n = 0usize;
            let mut last_success = 0usize;
            let xs_arr = LArray::from_vec(xs.to_vec());
            let mut bound_assignments =
                crate::tactic_do::do_::attr::exports::count_bvar_dependent_mvars(m, &xs_arr, &e)?;
            while crate::tactic_do::util::is_app_of_arity(&sigmas, LIST_CONS.get(), 3) {
                n += 1;
                let sigma = crate::tactic_do::util::get_app_args(&sigmas)[1].clone();
                let s = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(m, sigma)?;
                e = crate::data::vocab::expr2::beta(e, LArray::from_vec(vec![s]));
                let r = crate::simp::main::exports::meta_simp(
                    m,
                    e,
                    sctx.clone(),
                    LArray::new(),
                    lean_types::Option::none(),
                    &crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                        .get()
                        .clone(),
                )?;
                e = r.fst().expr().clone();
                let count = crate::tactic_do::do_::attr::exports::count_bvar_dependent_mvars(m, &xs_arr, &e)?;
                if count < bound_assignments
                    || matches!(
                        crate::data::vocab::expr::get_app_fn_prime(&e).view(),
                        lean_types::lean::expr::ExprView::Mvar { .. }
                    )
                {
                    last_success = n;
                    bound_assignments = count;
                }
                sigmas = m.whnf_r(crate::tactic_do::util::get_app_args(&sigmas)[2].clone())?;
            }
            Ok(Nat::small(last_success))
        })
    })
}

/// `getAsyncConstInfo declName` (`throwUnknownConstant` when missing).
fn async_const_info(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> MetaResult<lean_types::lean::environment::AsyncConstantInfo> {
    crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)
}

/// `unfoldSpecEqn? declName`: the unfold theorem `declName.eq_def` a definition in a simp set's
/// `toUnfold` rewrites through; `none` for a recursive definition.
pub fn unfold_spec_eqn_q(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Option<Name>> {
    if crate::meta::completion_name::exports::is_recursive_definition(
        m.inner_mut(),
        decl_name.clone(),
    )? {
        return Ok(None);
    }
    crate::meta::eqns::get_unfold_eqn_for_q(m, decl_name, true)
}

/// `simpSpecTheorems entries prio`: the spec theorems the simp entries contribute (equations keyed
/// on their left-hand side at `prio`, skipping overlap-hypothesis equations; a definition to
/// unfold through `f.eq_def` at priority 0); a malformed entry is traced and skipped.
pub fn simp_spec_theorems(
    m: &mut MetaM<'_>,
    entries: &[lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry],
    prio: &Nat,
) -> MetaResult<Vec<VCGenSpecAttrSpecTheorem>> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        OriginView, SimpEntryView, SimpTheoremApi,
    };
    let mut result = Vec::new();
    for entry in entries {
        match entry.view() {
            SimpEntryView::Thm { a0: thm } => match thm.origin().view() {
                OriginView::Decl { decl_name, .. } => {
                    let decl_name = decl_name.clone();
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            let ty = async_constant_val(m, &decl_name)?.r#type().clone();
                            if has_overlap_hypothesis(&ty) {
                                trace(m, TRACE_SPEC_ATTR.get(), || {
                                    m!("Skipping overlap-hypothesis equation ", decl_name.clone())
                                })?;
                                Ok(None)
                            } else {
                                mk_spec_theorem_from_simp_decl_q(m, &decl_name, prio)
                            }
                        },
                        |m, e: lean_types::lean::exception::Exception| {
                            trace(m, TRACE_SPEC_ATTR.get(), || {
                                m!(
                                    "Failed to add simp spec ",
                                    decl_name.clone(),
                                    ": ",
                                    crate::env::exception::to_message_data(e)
                                )
                            })?;
                            Ok(None)
                        },
                    )?;
                    result.extend(r);
                }
                OriginView::Stx { .. } => {
                    let key = crate::simp::simp_theorems::exports::origin_key(thm.origin());
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            let ty = m.infer_type(thm.proof().clone())?;
                            if has_overlap_hypothesis(&ty) {
                                trace(m, TRACE_SPEC_ATTR.get(), || {
                                    m!("Skipping overlap-hypothesis equation ", key.clone())
                                })?;
                                Ok(None)
                            } else {
                                let lps =
                                    List::from_vec(thm.level_params().iter().cloned().collect());
                                mk_spec_theorem_from_simp_expr_q(
                                    m,
                                    &Syntax::missing(),
                                    thm.proof(),
                                    &lps,
                                    prio,
                                )
                            }
                        },
                        |m, e: lean_types::lean::exception::Exception| {
                            trace(m, TRACE_SPEC_ATTR.get(), || {
                                m!(
                                    "Failed to add simp spec ",
                                    key.clone(),
                                    ": ",
                                    crate::env::exception::to_message_data(e)
                                )
                            })?;
                            Ok(None)
                        },
                    )?;
                    result.extend(r);
                }
                _ => {}
            },
            SimpEntryView::ToUnfold { a0: decl_name } => {
                let decl_name = decl_name.clone();
                let r = lean_obj::except::try_catch(
                    m,
                    |m| match unfold_spec_eqn_q(m, &decl_name)? {
                        Some(eq_def) => {
                            mk_spec_theorem_from_simp_decl_q(m, &eq_def, &Nat::small(0))
                        }
                        None => Ok(None),
                    },
                    |m, e: lean_types::lean::exception::Exception| {
                        trace(m, TRACE_SPEC_ATTR.get(), || {
                            m!(
                                "Failed to add unfold spec ",
                                decl_name.clone(),
                                ": ",
                                crate::env::exception::to_message_data(e)
                            )
                        })?;
                        Ok(None)
                    },
                )?;
                result.extend(r);
            }
            SimpEntryView::ToUnfoldThms { .. } => {}
        }
    }
    Ok(result)
}

/// `specEraseProofs declName`: the spec proofs annotating `declName` contributed, so `[-foo]`
/// erases exactly them.
pub fn spec_erase_proofs(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> MetaResult<Vec<VCGenSpecAttrSpecProof>> {
    use lean_types::lean::environment::AsyncConstantInfoApi;
    if mk_spec_theorem_from_const(m, decl_name, &Nat::small(1000))?.is_some() {
        return Ok(vec![VCGenSpecAttrSpecProof::global(decl_name.clone())]);
    }
    let async_info = async_const_info(m, decl_name)?;
    let info = crate::env::environment::aci_to_constant_val(async_info.clone());
    if calls::is_prop(m, info.r#type().clone())? {
        return Ok(vec![VCGenSpecAttrSpecProof::global(decl_name.clone())]);
    }
    if matches!(
        async_info.kind(),
        lean_types::lean::environment::ConstantKind::Defn
    ) {
        let entries = crate::simp::simp_theorems::exports::mk_simp_entry_of_decl_to_unfold(
            m,
            decl_name.clone(),
        )?;
        let entries: Vec<_> = entries.iter().cloned().collect();
        let thms = simp_spec_theorems(m, &entries, &Nat::small(1000))?;
        return Ok(thms.iter().map(|t| t.proof().clone()).collect());
    }
    Ok(Vec::new())
}

/// `ScopedEnvExtension.add ext b kind` at `MetaM`: `modifyEnv (ext.addCore · b kind (← getCurrNamespace))`
/// (`MonadEnv MetaM`'s `modifyEnv` resets both `Core.State.cache` and `Meta.State.cache`).
fn spec_ext_add(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    b: lean_obj::Obj,
    kind: lean_types::lean::attributes::AttributeKind,
) {
    use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
    let ns = m.inner().ctx().to_cold().curr_namespace().clone();
    let ext = <lean_types::lean::scoped_env_extension::ScopedEnvExtension<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    > as lean_obj::Value>::from_obj(ext.clone());
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::scoped_env_extension::add_core(
            env,
            ext,
            b,
            lean_types::lean::attributes::AttributeKind::from_repr(kind as u8),
            ns,
        )
    });
}

/// The legacy `SpecExtension.addSpecTheoremFromConst ext declName prio attrKind`.
pub fn do_add_spec_theorem_from_const(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    prio: &Nat,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> MetaResult<()> {
    let thm = do_mk_spec_theorem_from_const(m, decl_name, prio)?;
    spec_ext_add(m, ext, lean_obj::Value::into_obj(thm), attr_kind);
    Ok(())
}

/// The legacy `SpecExtension.addSpecTheoremFromLocal ext fvar prio`: a local entry.
pub fn do_add_spec_theorem_from_local(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    fvar: &FVarId,
    prio: &Nat,
) -> MetaResult<()> {
    let thm = do_mk_spec_theorem_from_local(m, fvar, prio)?;
    spec_ext_add(
        m,
        ext,
        lean_obj::Value::into_obj(thm),
        lean_types::lean::attributes::AttributeKind::Local,
    );
    Ok(())
}

/// `SpecExtension.addSpecTheoremFromConst ext declName prio attrKind`.
pub fn add_spec_theorem_from_const(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    prio: &Nat,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> MetaResult<()> {
    let Some(thm) = mk_spec_theorem_from_const(m, decl_name, prio)? else {
        return throw_error(m, m!("invalid 'spec', expected `Triple` or `⊑ wp`"));
    };
    spec_ext_add(m, ext, lean_obj::Value::into_obj(thm), attr_kind);
    Ok(())
}

/// `SpecExtension.addSpecTheoremFromLocal ext fvar prio`: a local entry.
pub fn add_spec_theorem_from_local(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    fvar: &FVarId,
    prio: &Nat,
) -> MetaResult<()> {
    let Some(thm) = mk_spec_theorem_from_local(m, fvar, prio)? else {
        return throw_error(m, m!("invalid 'spec', expected `Triple` or `⊑ wp`"));
    };
    spec_ext_add(
        m,
        ext,
        lean_obj::Value::into_obj(thm),
        lean_types::lean::attributes::AttributeKind::Local,
    );
    Ok(())
}

/// `SpecExtension.addSimpSpecTheoremsFromConst ext declName prio attrKind`: an equational
/// proposition registered directly; a definition registered through the specs its simp entries
/// contribute; anything else throws.
pub fn add_simp_spec_theorems_from_const(
    m: &mut MetaM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
    prio: &Nat,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> MetaResult<()> {
    use lean_types::lean::environment::AsyncConstantInfoApi;
    let async_info = async_const_info(m, decl_name)?;
    let info = crate::env::environment::aci_to_constant_val(async_info.clone());
    if calls::is_prop(m, info.r#type().clone())? {
        if let Some(thm) = mk_spec_theorem_from_simp_decl_q(m, decl_name, prio)? {
            spec_ext_add(m, ext, lean_obj::Value::into_obj(thm), attr_kind);
        }
        Ok(())
    } else if matches!(
        async_info.kind(),
        lean_types::lean::environment::ConstantKind::Defn
    ) {
        let entries = crate::simp::simp_theorems::exports::mk_simp_entry_of_decl_to_unfold(
            m,
            decl_name.clone(),
        )?;
        let entries: Vec<_> = entries.iter().cloned().collect();
        for thm in simp_spec_theorems(m, &entries, prio)? {
            spec_ext_add(m, ext, lean_obj::Value::into_obj(thm), attr_kind);
        }
        Ok(())
    } else {
        throw_error(
            m,
            m!(
                "'",
                decl_name.clone(),
                "' is neither an equational theorem nor a definition with unfold equations"
            ),
        )
    }
}

/// `prio high` (`Init/Prelude`'s priority syntax: `high` is 10000).
const PRIO_HIGH: usize = 10000;

/// `explicitSpecPrio`: `eval_prio high + 3000`, the band of a spec named in `vcgen [...]`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.explicitSpecPrio",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn explicit_spec_prio() -> Nat {
    Nat::small(PRIO_HIGH + 3000)
}

/// `starSpecPrio`: `eval_prio high + 2000`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.starSpecPrio",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn star_spec_prio() -> Nat {
    Nat::small(PRIO_HIGH + 2000)
}

/// `unfoldSpecPrio`: `eval_prio high + 1000`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.unfoldSpecPrio",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn unfold_spec_prio() -> Nat {
    Nat::small(PRIO_HIGH + 1000)
}

static SIMP_S_PRED_CONFIG_V: lean_obj::LeanLazy<lean_types::lean::meta::basic::ConfigWithKey> =
    lean_obj::LeanLazy::new(|| {
        use lean_types::lean::meta::basic::{ConfigApi, ConfigWithKeyApi, ProjReductionKind};
        let base = crate::lean_globals::lean::meta::tactic::simp::simp_theorems::SIMP_GLOBAL_CONFIG
            .get()
            .config()
            .clone();
        let c = base
            .with_iota(true)
            .with_beta(true)
            .with_zeta(true)
            .with_zeta_delta(true)
            .with_proj(ProjReductionKind::YesWithDelta);
        crate::meta::basic_state::exports::config_to_config_with_key(c)
    });

/// `simpSPredConfig`: `simpGlobalConfig`'s configuration with `iota`, `beta`, `zeta`, `zetaDelta`
/// and `proj := .yesWithDelta` (built once, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.simpSPredConfig",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn simp_s_pred_config() -> lean_types::lean::meta::basic::ConfigWithKey {
    SIMP_S_PRED_CONFIG_V.get().clone()
}

/// `toMessageData` of the legacy `SpecProof` (its `ToMessageData` instance).
pub fn do_spec_proof_to_message_data(
    p: &DoSpecAttrSpecProof,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecProofView;
    match p.view() {
        DoSpecAttrSpecProofView::Global { decl_name } => crate::m!(
            "SpecProof.global ",
            crate::data::vocab::message::message_of_name(decl_name.clone())
        ),
        DoSpecAttrSpecProofView::Local { fvar_id } => crate::m!(
            "SpecProof.local ",
            crate::data::vocab::message_format::of_expr_port(crate::data::vocab::expr::mk_fvar(
                fvar_id.clone()
            ))
        ),
        DoSpecAttrSpecProofView::Stx { r#ref, proof, .. } => crate::m!(
            "SpecProof.stx _ ",
            crate::data::vocab::message_format::of_syntax(r#ref.clone()),
            " ",
            crate::data::vocab::message_format::of_expr_port(proof.clone())
        ),
        _ => unreachable!(),
    }
}

/// `toMessageData` of `SpecProof` (its `ToMessageData` instance).
pub fn spec_proof_to_message_data(
    p: &VCGenSpecAttrSpecProof,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecProofView;
    match p.view() {
        VCGenSpecAttrSpecProofView::Global { decl_name } => crate::m!(
            "SpecProof.global ",
            crate::data::vocab::message::message_of_name(decl_name.clone())
        ),
        VCGenSpecAttrSpecProofView::Local { fvar_id } => crate::m!(
            "SpecProof.local ",
            crate::data::vocab::message_format::of_expr_port(crate::data::vocab::expr::mk_fvar(
                fvar_id.clone()
            ))
        ),
        VCGenSpecAttrSpecProofView::Stx { r#ref, proof, .. } => crate::m!(
            "SpecProof.stx _ ",
            crate::data::vocab::message_format::of_syntax(r#ref.clone()),
            " ",
            crate::data::vocab::message_format::of_expr_port(proof.clone())
        ),
        _ => unreachable!(),
    }
}

lean_obj::import! {
    /// The legacy `instToMessageDataSpecProof`'s method (its lambda, ported).
    pap fn do_inst_to_message_data_spec_proof_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_instToMessageDataSpecProof___lam__0" / 1;
    /// `instToMessageDataSpecProof`'s method (its lambda, ported).
    pap fn inst_to_message_data_spec_proof_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instToMessageDataSpecProof___lam__0" / 1;
    /// The legacy `instHashableSpecProof`'s `hash` (its lambda, ported).
    pap fn do_inst_hashable_spec_proof_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_instHashableSpecProof___lam__0___boxed" / 1;
    /// `instHashableSpecProof`'s `hash` (its lambda, ported).
    pap fn inst_hashable_spec_proof_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instHashableSpecProof___lam__0___boxed" / 1;
    /// `instBEqSpecTheorem`'s `beq` (its lambda, ported).
    pap fn inst_beq_spec_theorem_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instBEqSpecTheorem___lam__0___boxed" / 2;
}

static DO_INST_TO_MESSAGE_DATA_SPEC_PROOF_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(do_inst_to_message_data_spec_proof_pap()));

/// The legacy `instToMessageDataSpecProof` (the instance is its one method's closure).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.instToMessageDataSpecProof",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn do_inst_to_message_data_spec_proof() -> lean_obj::Obj {
    DO_INST_TO_MESSAGE_DATA_SPEC_PROOF_V.get().clone()
}

static INST_TO_MESSAGE_DATA_SPEC_PROOF_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_to_message_data_spec_proof_pap()));

/// `instToMessageDataSpecProof` (the instance is its one method's closure).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.instToMessageDataSpecProof",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn inst_to_message_data_spec_proof() -> lean_obj::Obj {
    INST_TO_MESSAGE_DATA_SPEC_PROOF_V.get().clone()
}

/// `hash sp.key`: `Name.hash` (its cached hash).
fn name_hash(n: &Name) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(n.obj())
}

static DO_INST_HASHABLE_SPEC_PROOF_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(do_inst_hashable_spec_proof_pap()));

/// The legacy `instHashableSpecProof`: `hash sp := hash sp.key` (spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.SpecAttr.instHashableSpecProof",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn do_inst_hashable_spec_proof() -> lean_obj::Obj {
    DO_INST_HASHABLE_SPEC_PROOF_V.get().clone()
}

static INST_HASHABLE_SPEC_PROOF_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_hashable_spec_proof_pap()));

/// `instHashableSpecProof`: `hash sp := hash sp.key`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.instHashableSpecProof",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn inst_hashable_spec_proof() -> lean_obj::Obj {
    INST_HASHABLE_SPEC_PROOF_V.get().clone()
}

static INST_BEQ_SPEC_THEOREM_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_beq_spec_theorem_pap()));

/// `instBEqSpecTheorem`'s `beq a b`: `a.proof == b.proof` (`SpecProof`'s derived `BEq`).
pub fn spec_theorem_beq(
    a: &lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem,
    b: &lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem,
) -> bool {
    use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheoremApi;
    <lean_types::lean::elab::tactic::r#do::attr::kinds::VCGenSpecAttrSpecProof as lean_obj::HashEq>::lean_beq(
        a.proof().obj(),
        b.proof().obj(),
    )
}

/// `instBEqSpecTheorem`: `beq a b := a.proof == b.proof`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.SpecAttr.instBEqSpecTheorem",
    module = "Lean.Elab.Tactic.Do.Attr"
)]
pub fn inst_beq_spec_theorem() -> lean_obj::Obj {
    INST_BEQ_SPEC_THEOREM_V.get().clone()
}

lean_obj::import! {
    /// The legacy `SpecTheorem`'s derived `BEq` (`instBEqSpecTheorem.beq`, its derived function).
    pap fn do_inst_beq_spec_theorem_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_instBEqSpecTheorem_beq___boxed" / 2;
}

static DO_INST_BEQ_SPEC_THEOREM_V: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(do_inst_beq_spec_theorem_pap()));

/// The legacy `SpecTheorems.insert d e`: `{ d with specs := d.specs.insertKeyValue e.keys e }`.
pub fn do_spec_theorems_insert(
    d: DoSpecAttrSpecTheorems,
    e: DoSpecAttrSpecTheorem,
) -> DoSpecAttrSpecTheorems {
    let beq = lean_types::init::prelude::BEq::<DoSpecAttrSpecTheorem>::from_obj(
        DO_INST_BEQ_SPEC_THEOREM_V.get().clone(),
    );
    let keys = e.keys().clone();
    let specs = lean_obj::retype(crate::meta::discr_tree::basic::exports::insert_key_value(
        lean_obj::retype(beq),
        lean_obj::retype(d.specs().clone()),
        keys,
        lean_obj::Value::into_obj(e),
    ));
    d.with_specs(specs)
}

/// The legacy `SpecTheorems.isErased d thmId`: `d.erased.contains thmId`.
pub fn do_spec_theorems_is_erased(
    d: &DoSpecAttrSpecTheorems,
    thm_id: &DoSpecAttrSpecProof,
) -> bool {
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<DoSpecAttrSpecProof>::from_obj(
        d.erased().clone(),
    )
    .contains(thm_id)
}

/// The legacy `SpecTheorems.erase d thmId`: `{ d with erased := d.erased.insert thmId }`.
pub fn do_spec_theorems_erase(
    d: DoSpecAttrSpecTheorems,
    thm_id: DoSpecAttrSpecProof,
) -> DoSpecAttrSpecTheorems {
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    let erased = lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
        DoSpecAttrSpecProof,
    >::from_obj(d.erased().clone())
    .insert(thm_id);
    d.with_erased(erased.into_obj())
}

/// `SpecTheorems.insert d e`: `e` under its pattern, at the highest priority any spec with the same
/// proof already matching the pattern has (a pattern has no metavariables, so the empty
/// `MetavarContext` suffices for the match).
pub fn spec_theorems_insert(
    d: VCGenSpecAttrSpecTheorems,
    e: VCGenSpecAttrSpecTheorem,
) -> VCGenSpecAttrSpecTheorems {
    use lean_types::lean::meta::sym::pattern::PatternApi;
    let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    let specs_obj = DiscrTree::<lean_obj::Obj>::from_obj(d.specs().clone().into_obj());
    let matches = crate::sym::simp::discr_tree::get_match(&mctx, &specs_obj, e.pattern().pattern());
    let proof_kind_beq = |a: &VCGenSpecAttrSpecProof, b: &VCGenSpecAttrSpecProof| {
        <lean_types::lean::elab::tactic::r#do::attr::kinds::VCGenSpecAttrSpecProof as lean_obj::HashEq>::lean_beq(a.obj(), b.obj())
    };
    let priority = matches.iter().fold(e.priority().clone(), |pr, s| {
        let s = VCGenSpecAttrSpecTheorem::from_obj(s.clone());
        if proof_kind_beq(s.proof(), e.proof()) {
            if s.priority() > &pr {
                s.priority().clone()
            } else {
                pr
            }
        } else {
            pr
        }
    });
    let pattern = e.pattern().clone();
    let beq = lean_types::init::prelude::BEq::<lean_obj::Obj>::from_obj(inst_beq_spec_theorem());
    let specs = crate::sym::simp::discr_tree::insert_pattern(
        beq,
        specs_obj,
        pattern,
        e.with_priority(priority).into_obj(),
    );
    d.with_specs(DiscrTree::from_obj(specs.into_obj()))
}

/// `SpecTheorems.isErased d thmId`: `d.erased.contains thmId`.
pub fn spec_theorems_is_erased(
    d: &VCGenSpecAttrSpecTheorems,
    thm_id: &VCGenSpecAttrSpecProof,
) -> bool {
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    lean_types::lean::data::persistent_hash_set::PersistentHashSet::<VCGenSpecAttrSpecProof>::from_obj(d.erased().clone())
        .contains(thm_id)
}

/// `SpecTheorems.erase d thmId`: `{ d with erased := d.erased.insert thmId }`.
pub fn spec_theorems_erase(
    d: VCGenSpecAttrSpecTheorems,
    thm_id: VCGenSpecAttrSpecProof,
) -> VCGenSpecAttrSpecTheorems {
    use slean_rt::containers::phash_set::PersistentHashSetExt;
    let erased = lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
        VCGenSpecAttrSpecProof,
    >::from_obj(d.erased().clone())
    .insert(thm_id);
    d.with_erased(erased.into_obj())
}

/// `mkSpecExt`'s descriptor callbacks, `registerSimpleScopedEnvExtension`'s defaults as v4.37
/// compiles them. `finalizeImport` (`_lam_0`): `id`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt._lam_0", boxed)]
pub fn mk_spec_ext_finalize(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `mkSpecExt`'s `ofOLeanEntry` (`_lam_1`, an `ImportM` action returning its `EST.Out` cell):
/// `fun _ a => pure a`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt._lam_1", world, boxed)]
pub fn mk_spec_ext_of_olean_entry(
    _s: &lean_obj::Obj,
    a: lean_obj::Obj,
    _ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `mkSpecExt`'s `exportEntry?` (`_lam_2`): `.uniform (some e)`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt._lam_2", boxed)]
pub fn mk_spec_ext_export(env: &lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
    crate::meta::startup::export_uniform(env.clone(), e)
}

/// `mkSpecExt`'s `mkInitial` (`_lam_3`, given the initial state; an `IO` action returning its
/// `EST.Out` cell): `pure initial`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt._lam_3", world, boxed)]
pub fn mk_spec_ext_mk_initial(initial: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// The legacy `mkSpecExt`'s `finalizeImport` (`_lam_0`).
#[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt._lam_0", boxed)]
pub fn do_mk_spec_ext_finalize(s: &lean_obj::Obj) -> lean_obj::Obj {
    mk_spec_ext_finalize(s)
}

/// The legacy `mkSpecExt`'s `ofOLeanEntry` (`_lam_1`).
#[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt._lam_1", world, boxed)]
pub fn do_mk_spec_ext_of_olean_entry(
    s: &lean_obj::Obj,
    a: lean_obj::Obj,
    ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    mk_spec_ext_of_olean_entry(s, a, ctx)
}

/// The legacy `mkSpecExt`'s `exportEntry?` (`_lam_2`).
#[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt._lam_2", boxed)]
pub fn do_mk_spec_ext_export(env: &lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
    mk_spec_ext_export(env, e)
}

/// The legacy `mkSpecExt`'s `mkInitial` (`_lam_3`).
#[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt._lam_3", world, boxed)]
pub fn do_mk_spec_ext_mk_initial(initial: lean_obj::Obj) -> lean_obj::Obj {
    mk_spec_ext_mk_initial(initial)
}

pub mod exports {
    use super::*;
    pub use super::{
        do_mk_spec_ext_export, do_mk_spec_ext_finalize, do_mk_spec_ext_mk_initial,
        do_mk_spec_ext_of_olean_entry, mk_spec_ext_export, mk_spec_ext_finalize,
        mk_spec_ext_mk_initial, mk_spec_ext_of_olean_entry,
    };

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecExtension.addSpecTheoremFromConst", boxed, repr(x3 = u8))]
    pub fn do_add_spec_theorem_from_const(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        prio: Nat,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::do_add_spec_theorem_from_const(m, &ext, &decl_name, &prio, attr_kind)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.SpecAttr.SpecExtension.addSpecTheoremFromLocal",
        boxed
    )]
    pub fn do_add_spec_theorem_from_local(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        fvar: FVarId,
        prio: Nat,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::do_add_spec_theorem_from_local(m, &ext, &fvar, &prio)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecExtension.addSpecTheoremFromConst", boxed, repr(x3 = u8))]
    pub fn add_spec_theorem_from_const(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        prio: Nat,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::add_spec_theorem_from_const(m, &ext, &decl_name, &prio, attr_kind)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.VCGen.SpecAttr.SpecExtension.addSpecTheoremFromLocal",
        boxed
    )]
    pub fn add_spec_theorem_from_local(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        fvar: FVarId,
        prio: Nat,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::add_spec_theorem_from_local(m, &ext, &fvar, &prio)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecExtension.addSimpSpecTheoremsFromConst", boxed, repr(x3 = u8))]
    pub fn add_simp_spec_theorems_from_const(
        m: &mut MetaM<'_>,
        ext: lean_obj::Obj,
        decl_name: Name,
        prio: Nat,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::add_simp_spec_theorems_from_const(m, &ext, &decl_name, &prio, attr_kind)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecTheorems.insert")]
    pub fn do_spec_theorems_insert(
        d: DoSpecAttrSpecTheorems,
        e: DoSpecAttrSpecTheorem,
    ) -> DoSpecAttrSpecTheorems {
        super::do_spec_theorems_insert(d, e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecTheorems.isErased", boxed)]
    pub fn do_spec_theorems_is_erased(
        d: &DoSpecAttrSpecTheorems,
        thm_id: &DoSpecAttrSpecProof,
    ) -> bool {
        super::do_spec_theorems_is_erased(d, thm_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecTheorems.erase")]
    pub fn do_spec_theorems_erase(
        d: DoSpecAttrSpecTheorems,
        thm_id: DoSpecAttrSpecProof,
    ) -> DoSpecAttrSpecTheorems {
        super::do_spec_theorems_erase(d, thm_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecTheorems.insert")]
    pub fn spec_theorems_insert(
        d: VCGenSpecAttrSpecTheorems,
        e: VCGenSpecAttrSpecTheorem,
    ) -> VCGenSpecAttrSpecTheorems {
        super::spec_theorems_insert(d, e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecTheorems.isErased", boxed)]
    pub fn spec_theorems_is_erased(
        d: &VCGenSpecAttrSpecTheorems,
        thm_id: &VCGenSpecAttrSpecProof,
    ) -> bool {
        super::spec_theorems_is_erased(d, thm_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecTheorems.erase")]
    pub fn spec_theorems_erase(
        d: VCGenSpecAttrSpecTheorems,
        thm_id: VCGenSpecAttrSpecProof,
    ) -> VCGenSpecAttrSpecTheorems {
        super::spec_theorems_erase(d, thm_id)
    }

    /// The legacy `instToMessageDataSpecProof._lam_0`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.instToMessageDataSpecProof._lam_0")]
    pub fn do_spec_proof_to_message_data(p: lean_obj::Obj) -> lean_obj::Obj {
        super::do_spec_proof_to_message_data(&DoSpecAttrSpecProof::from_obj(p)).into_obj()
    }

    /// `instToMessageDataSpecProof._lam_0`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.instToMessageDataSpecProof._lam_0")]
    pub fn spec_proof_to_message_data(p: lean_obj::Obj) -> lean_obj::Obj {
        super::spec_proof_to_message_data(&VCGenSpecAttrSpecProof::from_obj(p)).into_obj()
    }

    /// The legacy `instHashableSpecProof._lam_0`: `hash sp.key`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.instHashableSpecProof._lam_0", boxed)]
    pub fn do_spec_proof_hash(p: &lean_obj::Obj) -> u64 {
        super::name_hash(&super::do_spec_proof_key(&DoSpecAttrSpecProof::from_obj(
            p.clone(),
        )))
    }

    /// `instHashableSpecProof._lam_0`: `hash sp.key`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.instHashableSpecProof._lam_0", boxed)]
    pub fn spec_proof_hash(p: &lean_obj::Obj) -> u64 {
        super::name_hash(&super::spec_proof_key(&VCGenSpecAttrSpecProof::from_obj(
            p.clone(),
        )))
    }

    /// `instBEqSpecTheorem._lam_0`: `a.proof == b.proof`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.instBEqSpecTheorem._lam_0", boxed)]
    pub fn spec_theorem_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
        use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem as T;
        u8::from(super::spec_theorem_beq(
            &T::from_obj(a.clone()),
            &T::from_obj(b.clone()),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.getSpecSimpTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_spec_simp_theorems(
        c: &mut lean_types::monad::CoreM<'_>,
    ) -> Result<
        lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        super::get_spec_simp_theorems(c)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecExtension.getTheorems", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn do_spec_extension_get_theorems(
        c: &mut lean_types::monad::CoreM<'_>,
        ext: &lean_obj::Obj,
    ) -> Result<
        lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        Ok(super::do_spec_extension_get_theorems(c, ext))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.getSpecTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn do_get_spec_theorems(
        c: &mut lean_types::monad::CoreM<'_>,
    ) -> Result<
        lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        Ok(super::do_get_spec_theorems(c))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecExtension.getTheorems", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn spec_extension_get_theorems(
        c: &mut lean_types::monad::CoreM<'_>,
        ext: &lean_obj::Obj,
    ) -> Result<
        lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        Ok(super::spec_extension_get_theorems(c, ext))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.getSpecTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_spec_theorems(
        c: &mut lean_types::monad::CoreM<'_>,
    ) -> Result<
        lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        Ok(super::get_spec_theorems(c))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.computeMVarBetaPotentialForSPred", boxed)]
    pub fn compute_m_var_beta_potential_for_s_pred(
        m: &mut MetaM<'_>,
        xs: LArray<Expr>,
        sigmas: Expr,
        e: Expr,
    ) -> MetaResult<Nat> {
        crate::tactic_do::util::init();
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::compute_m_var_beta_potential_for_s_pred(m, &xs, &sigmas, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.unfoldSpecEqn?", boxed)]
    pub fn unfold_spec_eqn_q(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<LOption<Name>> {
        crate::tactic_do::util::init();
        super::unfold_spec_eqn_q(m, &decl_name).map(LOption::from_option)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.simpSpecTheorems", boxed)]
    pub fn simp_spec_theorems(
        m: &mut MetaM<'_>,
        entries: &LArray<lean_types::lean::meta::tactic::simp::simp_theorems::SimpEntry>,
        prio: Nat,
    ) -> MetaResult<LArray<VCGenSpecAttrSpecTheorem>> {
        crate::tactic_do::util::init();
        let entries: Vec<_> = entries.iter().cloned().collect();
        super::simp_spec_theorems(m, &entries, &prio).map(LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.specEraseProofs", boxed)]
    pub fn spec_erase_proofs(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<VCGenSpecAttrSpecProof>> {
        crate::tactic_do::util::init();
        super::spec_erase_proofs(m, &decl_name).map(LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.isSpecInvariantType", boxed)]
    pub fn is_spec_invariant_type(
        env: lean_types::lean::environment::LeanEnvironment,
        ty: &Expr,
    ) -> bool {
        crate::tactic_do::util::init();
        super::is_spec_invariant_type(&env, ty)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.mkSpecTheorem",
        boxed
    )]
    pub fn do_mk_spec_theorem(
        m: &mut MetaM<'_>,
        ty: Expr,
        proof: DoSpecAttrSpecProof,
        prio: Nat,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::tactic_do::util::init();
        super::do_mk_spec_theorem(m, &ty, proof, &prio)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecTheoremFromConst", boxed)]
    pub fn do_mk_spec_theorem_from_const(
        m: &mut MetaM<'_>,
        decl_name: Name,
        prio: Nat,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::tactic_do::util::init();
        super::do_mk_spec_theorem_from_const(m, &decl_name, &prio)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecTheoremFromLocal", boxed)]
    pub fn do_mk_spec_theorem_from_local(
        m: &mut MetaM<'_>,
        fvar: FVarId,
        prio: Nat,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::tactic_do::util::init();
        super::do_mk_spec_theorem_from_local(m, &fvar, &prio)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecTheoremFromStx", boxed)]
    pub fn do_mk_spec_theorem_from_stx(
        m: &mut MetaM<'_>,
        r: lean_types::init::prelude::Syntax,
        proof: Expr,
        prio: Nat,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::tactic_do::util::init();
        super::do_mk_spec_theorem_from_stx(m, &r, &proof, &prio)
    }
    use lean_types::Prod;

    fn inst(
        r: Instantiated,
    ) -> Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Prod<Expr, Expr>>> {
        let (xs, bs, p, t) = r;
        Prod::new(
            LArray::from_vec(xs),
            Prod::new(
                LArray::from_vec(bs.into_iter().map(Boxed::new).collect()),
                Prod::new(p, t),
            ),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecProof.key", boxed)]
    pub fn do_spec_proof_key(p: &DoSpecAttrSpecProof) -> Name {
        super::do_spec_proof_key(p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecProof.ofOrigin")]
    pub fn do_spec_proof_of_origin(o: Origin) -> LOption<DoSpecAttrSpecProof> {
        LOption::from_option(super::do_spec_proof_of_origin(&o))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecProof.getProof", boxed)]
    pub fn do_spec_proof_get_proof(
        m: &mut MetaM<'_>,
        p: DoSpecAttrSpecProof,
    ) -> MetaResult<Prod<List<Name>, Expr>> {
        let (a, b) = super::do_spec_proof_get_proof(m, &p)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.SpecProof.instantiate", boxed)]
    pub fn do_spec_proof_instantiate(
        m: &mut MetaM<'_>,
        p: DoSpecAttrSpecProof,
    ) -> MetaResult<Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Prod<Expr, Expr>>>> {
        Ok(inst(super::do_spec_proof_instantiate(m, &p)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.countBVarDependentMVars",
        boxed
    )]
    pub fn count_bvar_dependent_mvars(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        e: &Expr,
    ) -> MetaResult<Nat> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        Ok(Nat::small(super::count_bvar_dependent_mvars(m, &xs, e)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.VCGen.SpecAttr.etaExpandEqPattern"
    )]
    pub fn eta_expand_eq_pattern(pattern: Pattern, eq_ty: Expr) -> Prod<Pattern, Nat> {
        let (p, k) = super::eta_expand_eq_pattern(&pattern, &eq_ty);
        Prod::new(p, Nat::small(k))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.VCGen.SpecAttr.hasOverlapHypothesis",
        boxed
    )]
    pub fn has_overlap_hypothesis(e: &Expr) -> bool {
        super::has_overlap_hypothesis(e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheorem",
        boxed
    )]
    pub fn mk_spec_theorem(
        m: &mut MetaM<'_>,
        ty: Expr,
        proof: VCGenSpecAttrSpecProof,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(super::mk_spec_theorem(
            m, &ty, proof, &prio,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecProof.key", boxed)]
    pub fn spec_proof_key(p: &VCGenSpecAttrSpecProof) -> Name {
        super::spec_proof_key(p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecProof.ofOrigin")]
    pub fn spec_proof_of_origin(o: Origin) -> LOption<VCGenSpecAttrSpecProof> {
        LOption::from_option(super::spec_proof_of_origin(&o))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecProof.getProof", boxed)]
    pub fn spec_proof_get_proof(
        m: &mut MetaM<'_>,
        p: VCGenSpecAttrSpecProof,
    ) -> MetaResult<Prod<List<Name>, Expr>> {
        let (a, b) = super::spec_proof_get_proof(m, &p)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.tripleToWpProof?", boxed)]
    pub fn triple_to_wp_proof_q(
        m: &mut MetaM<'_>,
        proof: Expr,
        ty: Expr,
    ) -> MetaResult<LOption<Prod<Expr, Expr>>> {
        Ok(LOption::from_option(
            super::triple_to_wp_proof_q(m, &proof, &ty)?.map(|(a, b)| Prod::new(a, b)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.SpecProof.instantiate", boxed)]
    pub fn spec_proof_instantiate(
        m: &mut MetaM<'_>,
        p: VCGenSpecAttrSpecProof,
    ) -> MetaResult<Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Prod<Expr, Expr>>>> {
        Ok(inst(super::spec_proof_instantiate(m, &p)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.eraseUnusedVarsFromPattern")]
    pub fn erase_unused_vars_from_pattern(p: Pattern) -> Pattern {
        super::erase_unused_vars_from_pattern(&p)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.progArgIdx?", boxed)]
    pub fn prog_arg_idx_q(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<LOption<Nat>> {
        Ok(LOption::from_option(
            super::prog_arg_idx_q(m, &decl_name)?.map(Nat::small),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.selectProg", boxed)]
    pub fn select_prog(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::select_prog(m, &ty)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecPatternFromExpr", boxed)]
    pub fn mk_spec_pattern_from_expr(
        m: &mut MetaM<'_>,
        expr: Expr,
        level_params: &List<Name>,
    ) -> MetaResult<Pattern> {
        super::mk_spec_pattern_from_expr(m, &expr, level_params)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheoremFromConst", boxed)]
    pub fn mk_spec_theorem_from_const(
        m: &mut MetaM<'_>,
        decl_name: Name,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(super::mk_spec_theorem_from_const(
            m, &decl_name, &prio,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheoremFromLocal", boxed)]
    pub fn mk_spec_theorem_from_local(
        m: &mut MetaM<'_>,
        fvar: FVarId,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(super::mk_spec_theorem_from_local(
            m, &fvar, &prio,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheoremFromStx", boxed)]
    pub fn mk_spec_theorem_from_stx(
        m: &mut MetaM<'_>,
        r: Syntax,
        proof: Expr,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(super::mk_spec_theorem_from_stx(
            m, &r, &proof, &prio,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheoremFromSimpDecl?", boxed)]
    pub fn mk_spec_theorem_from_simp_decl_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(
            super::mk_spec_theorem_from_simp_decl_q(m, &decl_name, &prio)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecTheoremFromSimpExpr?", boxed)]
    pub fn mk_spec_theorem_from_simp_expr_q(
        m: &mut MetaM<'_>,
        r: Syntax,
        proof: Expr,
        level_params: &List<Name>,
        prio: Nat,
    ) -> MetaResult<LOption<VCGenSpecAttrSpecTheorem>> {
        Ok(LOption::from_option(
            super::mk_spec_theorem_from_simp_expr_q(m, &r, &proof, level_params, &prio)?,
        ))
    }
}

#[allow(dead_code)]
fn _trace_used(m: &mut MetaM<'_>) -> MetaResult<()> {
    trace(m, TRACE_SPEC_ATTR.get(), || m!(""))?;
    Ok(())
}

/// `Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._lam_0`: `forwardedAttrs := fun _ => #[]`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._lam_0", boxed)]
pub fn mk_spec_attr_forwarded_attrs(_stx: &lean_obj::Obj) -> lean_obj::LArray<lean_obj::Obj> {
    lean_obj::LArray::new()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_meta_discrtree_empty_redarg() -> lean_obj::Obj = "l_Lean_Meta_DiscrTree_empty___redArg";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr6";
        fn f_l_lean_persistenthashmap_empty_at_00lean_elab_tactic_do_specattr_instinhabitedspectheorems_default_spec_0_redarg() -> lean_obj::Obj = "l_Lean_PersistentHashMap_empty___at___00Lean_Elab_Tactic_Do_SpecAttr_instInhabitedSpecTheorems_default_spec__0___redArg";
        fn f_l_lean_persistenthashmap_empty_at_00lean_elab_tactic_vcgen_specattr_instinhabitedspectheorems_default_spec_0_redarg() -> lean_obj::Obj = "l_Lean_PersistentHashMap_empty___at___00Lean_Elab_Tactic_VCGen_SpecAttr_instInhabitedSpecTheorems_default_spec__0___redArg";
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_0_forwarded() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__0___boxed" / 1;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__1___boxed" / 6;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_1_boxed_6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__2___boxed" / 12;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_2_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecAttr___lam__3___boxed" / 5;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecext_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecExt___lam__0___boxed" / 1;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecext_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecExt___lam__1___boxed" / 4;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecext_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecExt___lam__2___boxed" / 2;
        pap fn p_l_lean_elab_tactic_do_specattr_mkspecext_lam_3_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_mkSpecExt___lam__3___boxed" / 2;
        pap fn p_l_lean_scopedenvextension_addimportedglobals_boxed_6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_ScopedEnvExtension_addImportedGlobals___boxed" / 9;
        pap fn p_l_lean_elab_tactic_do_specattr_spectheorems_insert_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_SpecAttr_SpecTheorems_insert" / 2;
        pap fn p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_mkSpecExt___lam__0___boxed" / 1;
        pap fn p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_mkSpecExt___lam__1___boxed" / 4;
        pap fn p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_mkSpecExt___lam__2___boxed" / 2;
        pap fn p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_3_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_mkSpecExt___lam__3___boxed" / 2;
        pap fn p_l_lean_elab_tactic_vcgen_specattr_spectheorems_insert_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_SpecAttr_SpecTheorems_insert" / 2;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_do_specattr_instinhabitedspectheorems_default_closed_0 "Lean.Elab.Tactic.Do.SpecAttr.instInhabitedSpecTheorems.default._closed_0" = {
        f_l_lean_meta_discrtree_empty_redarg()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr", module = "Lean.Elab.Tactic.Do.Attr")] pub c_l_lean_elab_tactic_do_specattr_mkspecattr "Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr" = {
        let v450_x_1 = c_l_lean_elab_tactic_do_specattr_mkspecattr_closed_5();
        let v453_x_1 = obj(p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_2_boxed_1(v450_x_1.clone()));
        let v446_x_1 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_7_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v446_x_2 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_2_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v446_x_3 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_1_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v446_x_4 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_0_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v446_x_5 = obj(p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_0_boxed_0());
        let v446_x_6 = boxed(1);
        let v453_x_2 = obj(p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_1_boxed_6(v446_x_6.clone(), v446_x_5.clone(), v446_x_4.clone(), v446_x_3.clone(), v446_x_2.clone(), v446_x_1.clone()));
        let v452_x_1 = 1u8;
        let v452_x_2 = s("Marks Hoare triple specifications and simp theorems for use with `vcgen`");
        let v452_x_3 = c_l_lean_elab_tactic_do_specattr_mkspecattr_closed_5();
        let v448_x_1 = s("mkSpecAttr");
        let v448_x_2 = s("SpecAttr");
        let v448_x_3 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_2_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v448_x_4 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_1_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v448_x_5 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_0_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v448_x_6 = c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_7_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2();
        let v452_x_4 = f_l_lean_name_mkstr6(v448_x_6.clone(), v448_x_5.clone(), v448_x_4.clone(), v448_x_3.clone(), v448_x_2.clone(), v448_x_1.clone());
        let v453_x_3 = ctor(0, [v452_x_4.clone(), v452_x_3.clone(), v452_x_2.clone()], 1).u8(0, v452_x_1).finish();
        let v453_x_0 = obj(p_l_lean_elab_tactic_do_specattr_mkspecattr_lam_0_forwarded());
        ctor(0, [v453_x_3.clone(), v453_x_2.clone(), v453_x_1.clone(), v453_x_0.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_do_specattr_mkspecattr_closed_5 "Lean.Elab.Tactic.Do.SpecAttr.mkSpecAttr._closed_5" = { let x_1 = s("spec"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt", module = "Lean.Elab.Tactic.Do.Attr")] pub c_l_lean_elab_tactic_do_specattr_mkspecext "Lean.Elab.Tactic.Do.SpecAttr.mkSpecExt" = {
        // `{ name := `specMap, addEntry := insert, addImportedEntry := insert, initial,
        //    finalizeImport := _lam_0, exportEntry? := _lam_2, entryDecl? := none,
        //    importGlobals := addImportedGlobals (_lam_3 initial) _lam_1 insert }`
        let initial = ctor(0, [
            c_l_lean_elab_tactic_do_specattr_instinhabitedspectheorems_default_closed_0(),
            f_l_lean_persistenthashmap_empty_at_00lean_elab_tactic_do_specattr_instinhabitedspectheorems_default_spec_0_redarg(),
        ], 0).finish();
        let insert = obj(p_l_lean_elab_tactic_do_specattr_spectheorems_insert_0());
        let import_globals = obj(p_l_lean_scopedenvextension_addimportedglobals_boxed_6(
            boxed(0),
            boxed(0),
            boxed(0),
            obj(p_l_lean_elab_tactic_do_specattr_mkspecext_lam_3_boxed_1(initial.clone())),
            obj(p_l_lean_elab_tactic_do_specattr_mkspecext_lam_1_boxed_0()),
            insert.clone(),
        ));
        ctor(0, [
            f_l_lean_name_mkstr1(s("specMap")),
            insert.clone(),
            insert,
            initial,
            obj(p_l_lean_elab_tactic_do_specattr_mkspecext_lam_0_boxed_0()),
            obj(p_l_lean_elab_tactic_do_specattr_mkspecext_lam_2_boxed_0()),
            boxed(0),
            import_globals,
        ], 2).u8(0, 0).u8(1, 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt", module = "Lean.Elab.Tactic.Do.Attr")] pub c_l_lean_elab_tactic_vcgen_specattr_mkspecext "Lean.Elab.Tactic.VCGen.SpecAttr.mkSpecExt" = {
        // As the legacy extension's, named `internalSpecMap`.
        let initial = ctor(0, [
            c_l_lean_elab_tactic_do_specattr_instinhabitedspectheorems_default_closed_0(),
            f_l_lean_persistenthashmap_empty_at_00lean_elab_tactic_vcgen_specattr_instinhabitedspectheorems_default_spec_0_redarg(),
        ], 0).finish();
        let insert = obj(p_l_lean_elab_tactic_vcgen_specattr_spectheorems_insert_0());
        let import_globals = obj(p_l_lean_scopedenvextension_addimportedglobals_boxed_6(
            boxed(0),
            boxed(0),
            boxed(0),
            obj(p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_3_boxed_1(initial.clone())),
            obj(p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_1_boxed_0()),
            insert.clone(),
        ));
        ctor(0, [
            f_l_lean_name_mkstr1(s("internalSpecMap")),
            insert.clone(),
            insert,
            initial,
            obj(p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_0_boxed_0()),
            obj(p_l_lean_elab_tactic_vcgen_specattr_mkspecext_lam_2_boxed_0()),
            boxed(0),
            import_globals,
        ], 2).u8(0, 0).u8(1, 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_0_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2 "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._closed_0._@.Lean.Elab.Tactic.Do.Attr.1315642830._hygCtx._hyg.2" = {
        s("Elab")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_1_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2 "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._closed_1._@.Lean.Elab.Tactic.Do.Attr.1315642830._hygCtx._hyg.2" = {
        s("Tactic")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_2_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2 "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._closed_2._@.Lean.Elab.Tactic.Do.Attr.1315642830._hygCtx._hyg.2" = {
        s("Do")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_do_attr_0_lean_elab_tactic_do_specattr_initfn_closed_7_00_x40_lean_elab_tactic_do_attr_1315642830_hygctx_hyg_2 "_private.Lean.Elab.Tactic.Do.Attr.0.Lean.Elab.Tactic.Do.SpecAttr.initFn._closed_7._@.Lean.Elab.Tactic.Do.Attr.1315642830._hygCtx._hyg.2" = {
        s("Lean")
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "attr/derived.rs"]
pub mod derived;
