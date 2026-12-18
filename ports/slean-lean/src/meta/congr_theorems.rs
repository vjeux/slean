//! Port of Lean v4.36.0's `src/Lean/Meta/CongrTheorems.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `simp`'s congruence argument kinds (`getCongrSimpKinds`,
//! `getCongrSimpKindsForArgZero`) and the heterogeneous congruence theorems (`mkHCongrWithArity`,
//! `mkHCongr`) and the simp congruence theorems (`mkCongrSimpCore?`, its casts through
//! `substCore`, `mkCongrSimp?`).

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::basic::{FunInfo, FunInfoApi as _, ParamInfoApi as _};
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem, CongrTheoremApi as _};

crate::static_name! {
    N_E = "e";
}

fn contains(xs: &LArray<Nat>, i: usize) -> bool {
    xs.iter().any(|n| *n == Nat::small(i))
}

/// `fixKindsForDependencies info kinds`.
fn fix_kinds_for_dependencies(info: &FunInfo, kinds: &mut [CongrArgKind]) {
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for i in 0..params.len() {
        for j in (i + 1)..params.len() {
            if contains(params[j].back_deps(), i) {
                if matches!(kinds[j], CongrArgKind::Eq | CongrArgKind::Fixed) {
                    kinds[i] = CongrArgKind::Fixed;
                    break;
                }
            }
        }
    }
}

/// `hasCastLike kinds`.
pub fn has_cast_like(kinds: &[CongrArgKind]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(k, CongrArgKind::Cast | CongrArgKind::SubsingletonInst))
}

/// `shouldUseSubsingletonInst info kinds i`.
fn should_use_subsingleton_inst(info: &FunInfo, kinds: &[CongrArgKind], i: usize) -> bool {
    let p = info.param_info().get(i).cloned().expect("a parameter");
    if p.is_dec_inst() {
        for j in p.back_deps().iter() {
            let j = j.to_u64().unwrap_or(u64::MAX) as usize;
            if matches!(kinds.get(j), Some(CongrArgKind::Eq)) {
                return true;
            }
        }
    }
    false
}

/// `getClassSubobjectMask? f`.
fn get_class_subobject_mask_q(m: &mut MetaM<'_>, f: &Expr) -> MetaResult<Option<Vec<bool>>> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::CtorInfo { val } = info.view() else {
        return Ok(None);
    };
    let val = val.clone();
    let env = m.env().clone();
    if !crate::env::class::is_class(env, val.induct()) {
        return Ok(None);
    }
    let num_params = val.num_params().to_u64().unwrap_or(0) as usize;
    let ty = {
        use lean_types::lean::declaration::ConstantValApi as _;
        val.to_constant_val().r#type().clone()
    };
    let induct = val.induct().clone();
    m.forall_telescope_reducing(ty, true, false, |m, xs, _| {
        let env = m.env().clone();
        let mut mask = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            if i < num_params {
                mask.push(false);
            } else {
                let decl = m.get_fvar_local_decl(x)?;
                let user_name = local_decl_user_name(&decl);
                mask.push(
                    crate::env::structure::is_subobject_field_q(
                        env.clone(),
                        induct.clone(),
                        user_name,
                    )
                    .get()
                    .is_some(),
                );
            }
        }
        Ok(Some(mask))
    })
}

/// `getCongrSimpKinds f info`.
pub fn get_congr_simp_kinds(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
) -> MetaResult<Vec<CongrArgKind>> {
    let mut result: Vec<CongrArgKind> = Vec::new();
    let mask = get_class_subobject_mask_q(m, f)?;
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for (i, p) in params.iter().enumerate() {
        if contains(info.result_deps(), i) {
            result.push(CongrArgKind::Fixed);
        } else if p.is_prop() {
            result.push(CongrArgKind::Cast);
        } else if p.is_instance() {
            if let Some(mask) = &mask {
                if i < mask.len() && mask[i] {
                    result.push(CongrArgKind::Eq);
                    continue;
                }
            }
            if should_use_subsingleton_inst(info, &result, i) {
                result.push(CongrArgKind::SubsingletonInst);
            } else {
                result.push(CongrArgKind::Fixed);
            }
        } else {
            result.push(CongrArgKind::Eq);
        }
    }
    fix_kinds_for_dependencies(info, &mut result);
    Ok(result)
}

/// `getCongrSimpKindsForArgZero info`.
pub fn get_congr_simp_kinds_for_arg_zero(info: &FunInfo) -> Vec<CongrArgKind> {
    let mut result: Vec<CongrArgKind> = Vec::new();
    let params: Vec<_> = info.param_info().iter().cloned().collect();
    for (i, p) in params.iter().enumerate() {
        if contains(info.result_deps(), i) {
            result.push(CongrArgKind::Fixed);
        } else if i == 0 {
            result.push(CongrArgKind::Eq);
        } else if p.is_prop() {
            result.push(CongrArgKind::Cast);
        } else if p.is_instance() {
            if should_use_subsingleton_inst(info, &result, i) {
                result.push(CongrArgKind::SubsingletonInst);
            } else {
                result.push(CongrArgKind::Fixed);
            }
        } else {
            result.push(CongrArgKind::Fixed);
        }
    }
    fix_kinds_for_dependencies(info, &mut result);
    result
}

fn local_decl_user_name(d: &lean_types::lean::local_context::LocalDecl) -> Name {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!("LocalDecl: cdecl or ldecl"),
    }
}

fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

/// `mkHCongrWithArity f numArgs`.
pub fn mk_hcongr_with_arity(
    m: &mut MetaM<'_>,
    f: &Expr,
    num_args: usize,
) -> MetaResult<CongrTheorem> {
    let f_type = m.infer_type(f.clone())?;
    let ft2 = f_type.clone();
    m.forall_telescope_reducing_aux(f_type, Some(num_args), true, false, |m, xs, _| {
        let xs = xs.to_vec();
        m.forall_telescope_reducing_aux(ft2, Some(num_args), true, false, |m, ys, _| {
            let ys = ys.to_vec();
            if xs.len() != num_args {
                let msg = m!(
                    "failed to generate `hcongr` theorem: expected ",
                    crate::core::rt::message::of_text(&num_args.to_string()),
                    " arguments, but got ",
                    crate::core::rt::message::of_text(&xs.len().to_string()),
                    " for",
                    indent_expr(f)
                );
                return crate::meta::imports::throw_error_meta(m, msg);
            }
            let mut lctx = m.lctx().clone();
            for y in &ys {
                let id = fvar_id(y);
                let decl = crate::data::vocab::local_context::get_fvar_bang(lctx.clone(), y);
                let user_name = local_decl_user_name(&decl);
                let prime = slean_init::core_data::init::meta::defs::name_append_after(
                    user_name,
                    LString::new("'"),
                );
                lctx = crate::data::vocab::local_context::lctx_set_user_name(lctx, id, prime);
            }
            for y in &ys {
                lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                    lctx,
                    fvar_id(y),
                    BinderInfo::Default,
                );
            }
            for x in &xs {
                lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                    lctx,
                    fvar_id(x),
                    BinderInfo::Default,
                );
            }
            let insts = m.local_instances().clone();
            m.with_local_context(lctx, insts, |m| {
                with_new_eqs(
                    m,
                    &xs,
                    &ys,
                    0,
                    Vec::new(),
                    Vec::new(),
                    &mut |m, eqs, kinds| {
                        let mut hs = Vec::with_capacity(xs.len() * 3);
                        for ((x, y), eq) in xs.iter().zip(ys.iter()).zip(eqs.iter()) {
                            hs.push(x.clone());
                            hs.push(y.clone());
                            hs.push(eq.clone());
                        }
                        let lhs = xs
                            .iter()
                            .fold(f.clone(), |acc, x| Expr::app(acc, x.clone()));
                        let rhs = ys
                            .iter()
                            .fold(f.clone(), |acc, y| Expr::app(acc, y.clone()));
                        let heq = crate::meta::app_builder::mk_heq(m, lhs, rhs)?;
                        let congr_type = crate::meta::imports::mk_forall_fvars(
                            m,
                            &LArray::from_vec(hs),
                            heq,
                            false,
                            true,
                            true,
                            BinderInfo::Implicit,
                        )?;
                        let proof = mk_proof(m, &congr_type)?;
                        let kinds = LArray::from_vec(
                            kinds.iter().map(|k| lean_types::Boxed::new(*k)).collect(),
                        );
                        Ok(CongrTheorem::mk(congr_type, proof, kinds))
                    },
                )
            })
        })
    })
}

/// `mkHCongrWithArity.withNewEqs xs ys k` (its `loop`).
#[allow(clippy::too_many_arguments)]
fn with_new_eqs<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    ys: &[Expr],
    i: usize,
    eqs: Vec<Expr>,
    kinds: Vec<CongrArgKind>,
    k: &mut dyn FnMut(&mut MetaM<'_>, &[Expr], &[CongrArgKind]) -> MetaResult<T>,
) -> MetaResult<T> {
    if i >= xs.len() {
        return k(m, &eqs, &kinds);
    }
    let (x, y) = (xs[i].clone(), ys[i].clone());
    let x_type = crate::data::vocab::expr2::cleanup_annotations(m.infer_type(x.clone())?);
    let y_type = crate::data::vocab::expr2::cleanup_annotations(m.infer_type(y.clone())?);
    let name = slean_init::core_data::init::meta::defs::name_append_index_after(
        N_E.get().clone(),
        Nat::small(i + 1),
    );
    let (ty, kind) = if slean_leanobj::expr_eq::expr_eqv(&x_type, &y_type) {
        (crate::meta::app_builder::mk_eq(m, x, y)?, CongrArgKind::Eq)
    } else {
        (
            crate::meta::app_builder::mk_heq(m, x, y)?,
            CongrArgKind::Heq,
        )
    };
    m.with_local_decl(name, BinderInfo::Default, ty, |m, h| {
        let mut eqs = eqs;
        let mut kinds = kinds;
        eqs.push(h);
        kinds.push(kind);
        with_new_eqs(m, xs, ys, i + 1, eqs, kinds, k)
    })
}

fn binding_body(e: &Expr) -> Expr {
    crate::data::vocab::expr::binding_body_bang(e)
}

/// `mkHCongrWithArity.mkProof type`.
fn mk_proof(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Expr> {
    if let Some(p) = crate::data::util::recognizers::eq_q(ty).get() {
        return crate::meta::app_builder::mk_eq_refl(m, p.snd().fst().clone());
    }
    if let Some(p) = crate::data::util::recognizers::heq_q(ty).get() {
        return crate::meta::app_builder::mk_heq_refl(m, p.snd().fst().clone());
    }
    let ty0 = ty.clone();
    m.forall_telescope_reducing_aux(ty0, Some(1), true, false, |m, a, ty1| {
        let a = a[0].clone();
        let ty1c = ty1.clone();
        m.forall_telescope_reducing_aux(ty1c, Some(1), true, false, |m, b, motive| {
            let b = b[0].clone();
            let ty2 = slean_leanobj::instantiate::instantiate1(&binding_body(&ty1), &a);
            let (bn, bd) = match motive.view() {
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    ..
                } => (binder_name.clone(), binder_type.clone()),
                _ => unreachable!("mkProof: a forall motive"),
            };
            m.with_local_decl(bn, BinderInfo::Default, bd, |m, eq_pr| {
                let ty3 = binding_body(&ty2);
                let motive2 = binding_body(&motive);
                let minor = mk_proof(m, &ty3)?;
                let mut major = eq_pr.clone();
                let et = m.infer_type(eq_pr.clone())?;
                let et = m.whnf(et)?;
                if crate::data::util::recognizers::is_heq(&et) {
                    major = crate::meta::app_builder::mk_eq_of_heq(m, major, true)?;
                }
                let motive3 = crate::meta::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![b.clone()]),
                    motive2,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                let rec = crate::meta::app_builder::mk_eq_nd_rec(m, motive3, minor, major)?;
                crate::meta::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![a.clone(), b.clone(), eq_pr]),
                    rec,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )
            })
        })
    })
}

/// `mkHCongr f`.
pub fn mk_hcongr(m: &mut MetaM<'_>, f: &Expr) -> MetaResult<CongrTheorem> {
    let info =
        crate::meta::fun_info::exports::get_fun_info(m, f.clone(), lean_types::Option::none())?;
    let arity = info.param_info().len();
    mk_hcongr_with_arity(m, f, arity)
}

/// `String.isNat s` (v4.36): ASCII digits, with single underscores between digits as
/// separators, ending in a digit.
fn string_is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `isHCongrReservedNameSuffix s`: `s` is `hcongr_<n>`.
pub fn is_hcongr_reserved_name_suffix(s: &str) -> bool {
    match s.strip_prefix("hcongr_") {
        Some(rest) => string_is_nat(rest),
        None => false,
    }
}

crate::static_name! {
    N_SUBSINGLETON_ELIM_CONGR = "Subsingleton.elim";
    N_H_CONGR = "h";
}

/// `EqInfo` (private): how an argument's type is cast in `mkCongrSimpCore?`.
#[derive(Clone)]
enum EqInfo {
    /// `hyp fvarId`: the equation `fvarId` casts.
    Hyp(FVarId),
    /// `decSubsingleton lhs rhs`: two `Decidable` instances made equal by `Subsingleton.elim`.
    DecSubsingleton(FVarId, FVarId),
}

/// `getFVarId s fvarId`: the variable `s` maps `fvarId` to, else `fvarId`.
fn subst_fvar_id(
    s: &lean_types::lean::meta::tactic::f_var_subst::FVarSubst,
    fvar_id: &FVarId,
) -> FVarId {
    match crate::meta::meta_tactic::fvar_subst::exports::find_q(s, fvar_id).get() {
        Some(h) => crate::data::vocab::expr::fvar_id_bang(h),
        None => fvar_id.clone(),
    }
}

/// `mkCast fvarId type deps eqs`: `fvarId` cast to `type` by substituting the equations among
/// `eqs` that `deps` selects (a `Decidable` pair through an asserted `Subsingleton.elim`), in a
/// fresh metavariable.
fn mk_cast(
    m: &mut MetaM<'_>,
    fvar_id: &FVarId,
    ty: Expr,
    deps: &LArray<Nat>,
    eqs: &[Option<EqInfo>],
) -> MetaResult<Expr> {
    use lean_types::lean::metavar_context::MetavarKind;
    let eqs: Vec<EqInfo> = deps
        .iter()
        .filter_map(|idx| eqs[idx.to_small().unwrap_or(usize::MAX)].clone())
        .collect();
    if eqs.is_empty() {
        return Ok(Expr::fvar(fvar_id.clone()));
    }
    let mvar = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(ty),
        MetavarKind::Natural,
        Name::anonymous(),
    )?;
    let mut mvar_id = crate::data::vocab::expr::mvar_id_bang(&mvar);
    let mut s =
        <lean_types::lean::meta::tactic::f_var_subst::FVarSubst as lean_obj::Value>::from_obj(
            lean_obj::Obj::boxed(0),
        );
    for eq in eqs {
        match eq {
            EqInfo::Hyp(h) => {
                let h = subst_fvar_id(&s, &h);
                let r = crate::meta::meta_tactic::subst::exports::subst_core(
                    m, mvar_id, h, true, s, true, false,
                )?;
                s = r.fst().clone();
                mvar_id = r.snd().clone();
            }
            EqInfo::DecSubsingleton(l, r) => {
                let lhs = Expr::fvar(subst_fvar_id(&s, &l));
                let rhs = Expr::fvar(subst_fvar_id(&s, &r));
                let eq = m.with_mvar_context(&mvar_id.clone(), |m| {
                    crate::meta::app_builder::mk_eq(m, lhs.clone(), rhs.clone())
                })?;
                let h = m.with_mvar_context(&mvar_id.clone(), |m| {
                    crate::meta::app_builder::mk_app_m(
                        m,
                        N_SUBSINGLETON_ELIM_CONGR.get(),
                        &[lhs, rhs],
                    )
                })?;
                mvar_id = crate::meta::meta_tactic::assert::exports::assert(
                    m,
                    mvar_id,
                    N_H_CONGR.get().clone(),
                    eq,
                    h,
                )?;
                let p = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
                let (fv, mv) = (p.fst().clone(), p.snd().clone());
                let r = crate::meta::meta_tactic::subst::exports::subst_core(
                    m, mv, fv, true, s, true, false,
                )?;
                s = r.fst().clone();
                mvar_id = r.snd().clone();
            }
        }
    }
    let f = subst_fvar_id(&s, fvar_id);
    crate::meta::imports::mvar_id_assign(m, mvar_id, Expr::fvar(f))?;
    Ok(m.instantiate_mvars(mvar))
}

/// `withNext type k`: the first binder of `type` (annotations cleaned up) and the rest.
fn with_next<T>(
    m: &mut MetaM<'_>,
    ty: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr, Expr) -> MetaResult<T>,
) -> MetaResult<T> {
    m.forall_telescope_reducing_aux(ty.clone(), Some(1), true, false, |m, xs, ty| {
        k(m, xs[0].clone(), ty)
    })
}

/// `mkLambdaFVars xs e` with its default flags.
fn lambda_fvars(m: &mut MetaM<'_>, xs: Vec<Expr>, e: Expr) -> MetaResult<Expr> {
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `mkCongrSimpCore?.mkProof.go i type`: the proof of the congruence theorem `type` from the
/// `i`-th argument on: `Eq.rec` over each equation, `Eq.ndrec` over `Subsingleton.elim` for each
/// instance pair, `Eq.refl` at the end.
fn mk_congr_simp_proof_go(
    m: &mut MetaM<'_>,
    i: usize,
    ty: Expr,
    kinds: &[CongrArgKind],
) -> MetaResult<Expr> {
    const DECL: &str = "Lean.Meta.mkCongrSimpCore?.mkProof.go";
    if i == kinds.len() {
        let Some(lhs) = crate::data::util::recognizers::eq_q(&ty)
            .get()
            .map(|t| t.snd().fst().clone())
        else {
            return congr_unreachable(DECL, 355, 43);
        };
        return crate::meta::app_builder::mk_eq_refl(m, lhs);
    }
    with_next(m, &ty, |m, lhs, ty| match kinds[i] {
        CongrArgKind::Heq | CongrArgKind::FixedNoParam => congr_unreachable(DECL, 360, 34),
        CongrArgKind::Fixed | CongrArgKind::Cast => {
            let p = mk_congr_simp_proof_go(m, i + 1, ty, kinds)?;
            lambda_fvars(m, vec![lhs], p)
        }
        CongrArgKind::Eq => {
            let refl = crate::meta::app_builder::mk_eq_refl(m, lhs.clone())?;
            let type_sub = slean_leanobj::instantiate::instantiate_all(
                &binding_body(&binding_body(&ty)),
                &LArray::from_vec(vec![refl, lhs.clone()]),
            );
            with_next(m, &ty, |m, rhs, ty| {
                with_next(m, &ty, |m, heq, ty| {
                    let motive = lambda_fvars(m, vec![rhs.clone(), heq.clone()], ty)?;
                    let proof_sub = mk_congr_simp_proof_go(m, i + 1, type_sub, kinds)?;
                    let r = crate::meta::app_builder::mk_eq_rec(m, motive, proof_sub, heq.clone())?;
                    lambda_fvars(m, vec![lhs, rhs, heq], r)
                })
            })
        }
        CongrArgKind::SubsingletonInst => {
            let type_sub = slean_leanobj::instantiate::instantiate_all(
                &binding_body(&ty),
                &LArray::from_vec(vec![lhs.clone()]),
            );
            with_next(m, &ty, |m, rhs, ty| {
                let motive = lambda_fvars(m, vec![rhs.clone()], ty)?;
                let proof_sub = mk_congr_simp_proof_go(m, i + 1, type_sub, kinds)?;
                let heq = crate::meta::app_builder::mk_app_m(
                    m,
                    N_SUBSINGLETON_ELIM_CONGR.get(),
                    &[lhs.clone(), rhs.clone()],
                )?;
                let r = crate::meta::app_builder::mk_eq_nd_rec(m, motive, proof_sub, heq)?;
                lambda_fvars(m, vec![lhs, rhs], r)
            })
        }
    })
}

/// `mkCongrSimpCore?.mk?.go i rhss eqs hyps`: the theorem's hypotheses from the `i`-th argument
/// on (a right-hand side and an equation for `eq`, the argument itself for `fixed`, a cast for
/// `cast`, an instance for `subsingletonInst`), then its type and proof.
#[allow(clippy::too_many_arguments)]
fn mk_congr_simp_go(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
    kinds: &[CongrArgKind],
    subsingleton_inst_implicit_rhs: bool,
    lhss: &[Expr],
    i: usize,
    mut rhss: Vec<Expr>,
    mut eqs: Vec<Option<EqInfo>>,
    mut hyps: Vec<Expr>,
) -> MetaResult<CongrTheorem> {
    use lean_types::lean::expr::BinderInfo;
    if i == kinds.len() {
        let lhs = lhss
            .iter()
            .fold(f.clone(), |acc, x| Expr::app(acc, x.clone()));
        let rhs = rhss
            .iter()
            .fold(f.clone(), |acc, x| Expr::app(acc, x.clone()));
        let eq = crate::meta::app_builder::mk_eq(m, lhs, rhs)?;
        let ty = crate::meta::imports::mk_forall_fvars(
            m,
            &LArray::from_vec(hyps),
            eq,
            false,
            true,
            true,
            BinderInfo::Implicit,
        )?;
        let proof = mk_congr_simp_proof_go(m, 0, ty.clone(), kinds)?;
        let kinds = LArray::from_vec(kinds.iter().map(|k| lean_types::Boxed::new(*k)).collect());
        return Ok(CongrTheorem::mk(ty, proof, kinds));
    }
    hyps.push(lhss[i].clone());
    let go = |m: &mut MetaM<'_>, rhss, eqs, hyps| {
        mk_congr_simp_go(
            m,
            f,
            info,
            kinds,
            subsingleton_inst_implicit_rhs,
            lhss,
            i + 1,
            rhss,
            eqs,
            hyps,
        )
    };
    match kinds[i] {
        CongrArgKind::Heq | CongrArgKind::FixedNoParam => {
            congr_unreachable("Lean.Meta.mkCongrSimpCore?.mk?.go", 328, 38)
        }
        CongrArgKind::Eq => {
            use crate::meta::basic::LocalDeclExt as _;
            let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id(&lhss[i]))?;
            let user_name = local_decl_user_name(&decl);
            let bi = decl.binder_info();
            let ty = decl.type_().clone();
            m.with_local_decl(user_name.clone(), bi, ty, |m, rhs| {
                let eq_ty = crate::meta::app_builder::mk_eq(m, lhss[i].clone(), rhs.clone())?;
                let eq_name = slean_init::core_data::init::meta::defs::name_append_before(
                    user_name,
                    lean_obj::LString::new("e_"),
                );
                m.with_local_decl(eq_name, BinderInfo::Default, eq_ty, |m, eq| {
                    rhss.push(rhs.clone());
                    eqs.push(Some(EqInfo::Hyp(fvar_id(&eq))));
                    hyps.push(rhs);
                    hyps.push(eq);
                    go(m, rhss, eqs, hyps)
                })
            })
        }
        CongrArgKind::Fixed => {
            rhss.push(lhss[i].clone());
            eqs.push(None);
            go(m, rhss, eqs, hyps)
        }
        CongrArgKind::Cast => {
            let t = m.infer_type(lhss[i].clone())?;
            let rhs_type = crate::data::vocab::expr2::replace_fvars(
                &t,
                &LArray::from_vec(lhss[..rhss.len()].to_vec()),
                &LArray::from_vec(rhss.clone()),
            );
            let back_deps = info
                .param_info()
                .get(i)
                .map(|p| p.back_deps().clone())
                .unwrap_or_default();
            let rhs = mk_cast(m, &fvar_id(&lhss[i]), rhs_type, &back_deps, &eqs)?;
            rhss.push(rhs);
            eqs.push(None);
            go(m, rhss, eqs, hyps)
        }
        CongrArgKind::SubsingletonInst => {
            let mut lctx = m.lctx().clone();
            lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                lctx,
                fvar_id(&lhss[i]),
                BinderInfo::Implicit,
            );
            m.with_lctx(lctx, |m| {
                let lhs = lhss[i].clone();
                let lhs_type = m.infer_type(lhs.clone())?;
                let rhs_type = crate::data::vocab::expr2::replace_fvars(
                    &lhs_type,
                    &LArray::from_vec(lhss[..rhss.len()].to_vec()),
                    &LArray::from_vec(rhss.clone()),
                );
                let rhs_bi = if subsingleton_inst_implicit_rhs {
                    BinderInfo::InstImplicit
                } else {
                    BinderInfo::Implicit
                };
                let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id(&lhss[i]))?;
                m.with_local_decl(local_decl_user_name(&decl), rhs_bi, rhs_type, |m, rhs| {
                    rhss.push(rhs.clone());
                    eqs.push(Some(EqInfo::DecSubsingleton(fvar_id(&lhs), fvar_id(&rhs))));
                    hyps.push(rhs);
                    go(m, rhss, eqs, hyps)
                })
            })
        }
    }
}

/// `mkCongrSimpCore?.mk? f info kinds`: the theorem over the first `kinds.size` binders of `f`'s
/// type, `none` when there are fewer or on any non-runtime exception.
fn mk_congr_simp_mk_q(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
    kinds: &[CongrArgKind],
    subsingleton_inst_implicit_rhs: bool,
) -> MetaResult<Option<CongrTheorem>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            let f_type = m.infer_type(f.clone())?;
            m.forall_telescope_reducing_aux(f_type, Some(kinds.len()), true, false, |m, lhss, _| {
                if lhss.len() != kinds.len() {
                    return Ok(None);
                }
                Ok(Some(mk_congr_simp_go(
                    m,
                    f,
                    info,
                    kinds,
                    subsingleton_inst_implicit_rhs,
                    lhss,
                    0,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                )?))
            })
        },
        |_, _| Ok(None),
    )
}

/// `mkCongrSimpCore? f info kinds subsingletonInstImplicitRhs`: the simp congruence theorem for
/// `kinds`, else (when some kind casts) for the kinds with casts and instances fixed.
pub fn mk_congr_simp_core_q(
    m: &mut MetaM<'_>,
    f: &Expr,
    info: &FunInfo,
    kinds: &[CongrArgKind],
    subsingleton_inst_implicit_rhs: bool,
) -> MetaResult<Option<CongrTheorem>> {
    if let Some(r) = mk_congr_simp_mk_q(m, f, info, kinds, subsingleton_inst_implicit_rhs)? {
        return Ok(Some(r));
    }
    if has_cast_like(kinds) {
        let kinds: Vec<CongrArgKind> = kinds
            .iter()
            .map(|k| match k {
                CongrArgKind::Cast | CongrArgKind::SubsingletonInst => CongrArgKind::Fixed,
                k => *k,
            })
            .collect();
        mk_congr_simp_mk_q(m, f, info, &kinds, subsingleton_inst_implicit_rhs)
    } else {
        Ok(None)
    }
}

/// `mkCongrSimp? f subsingletonInstImplicitRhs maxArgs?`: `mkCongrSimpCore?` over the
/// instantiated, annotation-free function's info and congruence kinds.
pub fn mk_congr_simp_q(
    m: &mut MetaM<'_>,
    f: Expr,
    subsingleton_inst_implicit_rhs: bool,
    max_args: Option<Nat>,
) -> MetaResult<Option<CongrTheorem>> {
    let f = crate::data::vocab::expr2::cleanup_annotations(m.instantiate_mvars(f));
    let info = crate::meta::fun_info::get_fun_info(m, &f, max_args)?;
    let kinds = get_congr_simp_kinds(m, &f, &info)?;
    mk_congr_simp_core_q(m, &f, &info, &kinds, subsingleton_inst_implicit_rhs)
}

crate::static_name! {
    C_CONGR_THM = "congr.thm";
}

/// `PANIC at <decl> Lean.Meta.CongrTheorems:<line>:<col>: unreachable code has been reached`,
/// then `default` (a `MetaM` default throws the default exception).
fn congr_unreachable<T>(decl: &str, line: usize, col: usize) -> MetaResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at {decl} Lean.Meta.CongrTheorems:{line}:{col}: unreachable code has been reached"
    );
    let _: Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        lean_obj::LString::new(&text),
    );
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

/// The congruence theorem stored under the reserved name `thm_name` (realized first when not on
/// the current branch): its proof at `levels`, its type and its recorded argument kinds.
fn congr_theorem_for_reserved_name(
    m: &mut MetaM<'_>,
    thm_name: &Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    decl: &str,
    line: usize,
) -> MetaResult<Option<CongrTheorem>> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    if !crate::env::environment::contains_on_branch(&m.env(), thm_name) {
        crate::meta::reserved_name_action::execute_reserved_name_action(
            m.inner_mut(),
            thm_name.clone(),
        )?;
    }
    let proof = Expr::r#const(thm_name.clone(), levels);
    let ty = m.infer_type(proof.clone())?;
    let ext = crate::lean_globals::lean::meta::congr_theorems::CONGR_KINDS_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::mk(LArray::new());
    // v4.37's compiled `MapDeclarationExtension.find?` borrows the `Inhabited` instance.
    let kinds = crate::env::env_extension::map_find(
        &inhabited,
        ext,
        m.env(),
        thm_name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    );
    let Some(arg_kinds) = kinds.get().cloned() else {
        return congr_unreachable(decl, line, 8);
    };
    Ok(Some(CongrTheorem::mk(ty, proof, arg_kinds)))
}

/// `mkHCongrWithArityForConst? declName levels numArgs`: the reserved `hcongr_<numArgs>`
/// theorem of `declName`; none when anything fails.
pub fn mk_h_congr_with_arity_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
    num_args: &Nat,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(
        decl_name,
        lean_obj::LString::new(&format!("hcongr_{num_args}")),
    );
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkHCongrWithArityForConst?",
                461,
            )
        },
        |_, _| Ok(None),
    )
}

/// `mkCongrSimpForConst? declName levels`: the reserved `congr_simp` theorem of `declName`; a
/// failure is traced (`congr.thm`) and gives none.
pub fn mk_congr_simp_for_const_q(
    m: &mut MetaM<'_>,
    decl_name: Name,
    levels: lean_types::List<lean_types::lean::level::Level>,
) -> MetaResult<Option<CongrTheorem>> {
    let thm_name = Name::str(decl_name, lean_obj::LString::new("congr_simp"));
    lean_obj::except::try_catch(
        m,
        |m| {
            congr_theorem_for_reserved_name(
                m,
                &thm_name,
                levels,
                "Lean.Meta.mkCongrSimpForConst?",
                478,
            )
        },
        |m, ex| {
            if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_CONGR_THM.get()) {
                let msg = m!(
                    "failed to generate `",
                    crate::core::rt::message::of_name(&thm_name),
                    "` ",
                    crate::env::exception::to_message_data(ex)
                );
                crate::core::rt::trace::add_trace(m, C_CONGR_THM.get(), msg)?;
            }
            Ok(None)
        },
    )
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `mkCongrSimpCore? f info kinds subsingletonInstImplicitRhs`.
    #[lean_obj::lean_export("Lean.Meta.mkCongrSimpCore?", boxed)]
    pub fn mk_congr_simp_core_q(
        m: &mut MetaM<'_>,
        f: Expr,
        info: FunInfo,
        kinds: LArray<lean_types::Boxed<CongrArgKind>>,
        subsingleton_inst_implicit_rhs: bool,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        let kinds: Vec<CongrArgKind> = kinds.iter().map(|k| k.get()).collect();
        Ok(lean_types::Option::from_option(
            super::mk_congr_simp_core_q(m, &f, &info, &kinds, subsingleton_inst_implicit_rhs)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.mkCongrSimp?", boxed)]
    pub fn mk_congr_simp_q(
        m: &mut MetaM<'_>,
        f: Expr,
        subsingleton_inst_implicit_rhs: bool,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(super::mk_congr_simp_q(
            m,
            f,
            subsingleton_inst_implicit_rhs,
            max_args.get().cloned(),
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.mkHCongrWithArityForConst?", boxed)]
    pub fn mk_h_congr_with_arity_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
        num_args: Nat,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_h_congr_with_arity_for_const_q(m, decl_name, levels, &num_args)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.mkCongrSimpForConst?", boxed)]
    pub fn mk_congr_simp_for_const_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        levels: lean_types::List<lean_types::lean::level::Level>,
    ) -> MetaResult<lean_types::Option<CongrTheorem>> {
        Ok(lean_types::Option::from_option(
            super::mk_congr_simp_for_const_q(m, decl_name, levels)?,
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.isHCongrReservedNameSuffix", boxed)]
    pub fn is_hcongr_reserved_name_suffix(s: lean_obj::LString) -> bool {
        super::is_hcongr_reserved_name_suffix(s.as_str())
    }

    /// `isCongrReservedNameSuffix s`: `isHCongrReservedNameSuffix s || s == congrSimpSuffix`.
    #[lean_obj::lean_export("Lean.Meta.isCongrReservedNameSuffix", boxed)]
    pub fn is_congr_reserved_name_suffix(s: &lean_obj::LString) -> bool {
        super::is_hcongr_reserved_name_suffix(s.as_str()) || s.as_str() == "congr_simp"
    }
    use super::*;
    type Kinds = LArray<lean_types::Boxed<CongrArgKind>>;
    fn kinds(v: Vec<CongrArgKind>) -> Kinds {
        LArray::from_vec(v.into_iter().map(lean_types::Boxed::new).collect())
    }

    #[lean_obj::lean_export("Lean.Meta.getCongrSimpKinds", boxed)]
    pub fn get_congr_simp_kinds(m: &mut MetaM<'_>, f: Expr, info: &FunInfo) -> MetaResult<Kinds> {
        Ok(kinds(super::get_congr_simp_kinds(m, &f, info)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getCongrSimpKindsForArgZero", boxed)]
    pub fn get_congr_simp_kinds_for_arg_zero(
        m: &mut MetaM<'_>,
        info: &FunInfo,
    ) -> MetaResult<Kinds> {
        let _ = m;
        Ok(kinds(super::get_congr_simp_kinds_for_arg_zero(info)))
    }
    #[lean_obj::lean_export("Lean.Meta.mkHCongrWithArity", boxed)]
    pub fn mk_hcongr_with_arity(m: &mut MetaM<'_>, f: Expr, n: Nat) -> MetaResult<CongrTheorem> {
        super::mk_hcongr_with_arity(m, &f, n.to_u64().unwrap_or(u64::MAX) as usize)
    }
    #[lean_obj::lean_export("Lean.Meta.mkHCongr", boxed)]
    pub fn mk_hcongr(m: &mut MetaM<'_>, f: Expr) -> MetaResult<CongrTheorem> {
        super::mk_hcongr(m, &f)
    }
}
