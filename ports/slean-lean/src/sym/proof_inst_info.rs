//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/ProofInstInfo.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): which arguments of a function are proofs or instances
//! (`ProofInstInfo`), for constants and local declarations, cached in `Sym.State`, and the
//! preprocessing of types for pattern matching (`preprocessType`).
//!
//! Safe code over lean-types handles and lean-containers, calling slean-meta's
//! telescopes; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::eta::eta_reduce_all;
use lean_obj::{LArray, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::sym_m::{ProofInstArgInfo, ProofInstInfo};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;

name! {
    EQ = "Eq",
    IFF = "Iff",
}

/// `e.cleanupAnnotations`'s head and arguments when it is `c` applied to `n` arguments.
fn app_of_arity<'e>(e: &'e Expr, c: &Name, n: usize) -> Option<(&'e Expr, Vec<Expr>)> {
    let f = e.get_app_fn();
    match f.view() {
        ExprView::Const { decl_name, .. } if decl_name == c && e.get_app_num_args() == n => {
            Some((f, e.get_app_args()))
        }
        _ => None,
    }
}

/// `zetaReduceExceptDomainHaves type num? zetaDelta` (private): `type` zeta-reduced, but for the
/// `have`s of the domains of its first `num?` binders (all when `none`), which become the
/// hypotheses of the pattern variables: a `let` there is turned into a `have` and kept.
fn zeta_reduce_except_domain_haves(
    m: &mut MetaM<'_>,
    ty: &Expr,
    num: Option<usize>,
    zeta_delta: bool,
) -> Res<Expr> {
    zeta_reduce_except_domain_haves_go(m, ty, num, Vec::new(), Vec::new(), zeta_delta)
}

/// `zetaReduceExceptDomainHaves.go type num? subst xs`: `subst` instantiates the loose bound
/// variables of `type`; `xs` are the binders among them.
fn zeta_reduce_except_domain_haves_go(
    m: &mut MetaM<'_>,
    ty: &Expr,
    num: Option<usize>,
    mut subst: Vec<Expr>,
    xs: Vec<Expr>,
    zeta_delta: bool,
) -> Res<Expr> {
    if num != Some(0) {
        match ty.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = slean_leanobj::instantiate::instantiate_rev(
                    binder_type,
                    &LArray::from_vec(subst.clone()),
                );
                let d = crate::meta::let_to_have::let_to_have(m, &d)?;
                let d =
                    crate::meta::transform::exports::zeta_reduce(m, d, zeta_delta, false, true)?;
                let (body, bi) = (body.clone(), binder_info);
                return m.with_local_decl(binder_name.clone(), bi, d, move |m, x| {
                    let mut subst = subst;
                    let mut xs = xs;
                    subst.push(x.clone());
                    xs.push(x);
                    zeta_reduce_except_domain_haves_go(
                        m,
                        &body,
                        num.map(|n| n.saturating_sub(1)),
                        subst,
                        xs,
                        zeta_delta,
                    )
                });
            }
            ExprView::LetE { value, body, .. } => {
                let v = slean_leanobj::instantiate::instantiate_rev(
                    value,
                    &LArray::from_vec(subst.clone()),
                );
                subst.push(v);
                return zeta_reduce_except_domain_haves_go(m, body, num, subst, xs, zeta_delta);
            }
            _ => {}
        }
    }
    let e = slean_leanobj::instantiate::instantiate_rev(ty, &LArray::from_vec(subst));
    let e = crate::meta::transform::exports::zeta_reduce(m, e, zeta_delta, true, true)?;
    // `mkForallFVars xs e` (usedOnly false; usedLetOnly and generalizeNondepLet true;
    // binderInfoForMVars `.implicit`).
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(1),
    )
}

/// `preprocessType type zetaReduceLHSOnly zetaDelta num?`: the type, its assigned metavariables
/// instantiated first (a metavariable in a pattern is an opaque constant), with reducible constants
/// unfolded, beta-reduced, zeta-reduced (only the left-hand side of an equation or `Iff` under the
/// binders, when `zetaReduceLHSOnly`; otherwise but for the `have`s of the domains of its first
/// `num?` binders, the pattern variables) and eta-reduced.
pub fn preprocess_type(
    m: &mut MetaM<'_>,
    ty: Expr,
    zeta_reduce_lhs_only: bool,
    zeta_delta: bool,
    num: Option<usize>,
) -> Res<Expr> {
    let ty = m.instantiate_mvars(ty);
    let ty = crate::sym::sym_m::entry_unfold_reducible(m, ty)?;
    let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
    let ty = if zeta_reduce_lhs_only {
        let outer = ty.clone();
        m.forall_telescope(ty, false, move |m, xs, body| {
            // `match_expr body with`
            let body = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &body);
            let body = cleanup_annotations(&body);
            let xs = LArray::from_vec(xs.to_vec());
            if let Some((f, args)) = app_of_arity(&body, EQ.get(), 3) {
                let lhs = crate::meta::transform::exports::zeta_reduce(
                    m,
                    args[1].clone(),
                    zeta_delta,
                    true,
                    true,
                )?;
                let e = Expr::app(
                    Expr::app(Expr::app(f.clone(), args[0].clone()), lhs),
                    args[2].clone(),
                );
                // `mkForallFVars xs e` (usedOnly false; usedLetOnly and generalizeNondepLet true;
                // binderInfoForMVars `.implicit`).
                return crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &xs,
                    e,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                );
            }
            if let Some((f, args)) = app_of_arity(&body, IFF.get(), 2) {
                let lhs = crate::meta::transform::exports::zeta_reduce(
                    m,
                    args[0].clone(),
                    zeta_delta,
                    true,
                    true,
                )?;
                let e = Expr::app(Expr::app(f.clone(), lhs), args[1].clone());
                return crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &xs,
                    e,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                );
            }
            crate::meta::transform::exports::zeta_reduce(m, outer, zeta_delta, true, true)
        })?
    } else {
        zeta_reduce_except_domain_haves(m, &ty, num, zeta_delta)?
    };
    eta_reduce_all(m.inner_mut(), ty)
}

/// The export of `preprocessType type zetaReduceLHSOnly zetaDelta num?`.
#[lean_obj::lean_export("Lean.Meta.Sym.preprocessType", boxed)]
pub fn entry_preprocess_type(
    m: &mut MetaM<'_>,
    ty: Expr,
    zeta_reduce_lhs_only: bool,
    zeta_delta: bool,
    num: LOption<lean_obj::Nat>,
) -> Res<Expr> {
    let num = num
        .get()
        .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize));
    preprocess_type(m, ty, zeta_reduce_lhs_only, zeta_delta, num)
}

/// `e.cleanupAnnotations` (`match_expr`'s discriminant): `mdata` and `optParam`-like
/// annotations removed from the head.
fn cleanup_annotations(e: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e.clone())
}

/// `mkProofInstArgInfo? xs`: for each argument, whether it is a proof or an instance; `none`
/// when none is.
pub fn mk_proof_inst_arg_info_q(m: &mut MetaM<'_>, xs: &[Expr]) -> Res<LOption<ProofInstInfo>> {
    let mut args_info = Vec::new();
    let mut found = false;
    for x in xs {
        let ty = m.infer_type(x.clone())?;
        // v4.37's `isClass?` is monadic (spec 036 FR4).
        let is_instance = crate::sym::is_class::is_class_m(m, &ty)?.get().is_some();
        let is_proof = crate::meta::infer_type::exports::is_prop(m, ty)?;
        if is_instance || is_proof {
            found = true;
        }
        args_info.push(ProofInstArgInfo::mk(is_proof, is_instance));
    }
    if found {
        Ok(LOption::some(ProofInstInfo::mk(LArray::from_vec(
            args_info,
        ))))
    } else {
        Ok(LOption::none())
    }
}

/// `mkProofInstInfo? declName`: [`mk_proof_inst_arg_info_q`] on the arguments of the
/// preprocessed type of `declName`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkProofInstInfo?", boxed)]
pub fn mk_proof_inst_info_q(m: &mut MetaM<'_>, decl_name: Name) -> Res<LOption<ProofInstInfo>> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = preprocess_type(
        m,
        crate::data::vocab::declaration::ci_type(&info),
        false,
        false,
        None,
    )?;
    m.forall_telescope_reducing(ty, false, false, |m, xs, _| mk_proof_inst_arg_info_q(m, xs))
}

/// `getProofInstInfo? declName`, cached in `Sym.State.proofInstInfo`.
#[lean_obj::lean_export("Lean.Meta.Sym.getProofInstInfo?", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn get_proof_inst_info_q(s: &mut SymM<'_>, decl_name: Name) -> Res<LOption<ProofInstInfo>> {
    type Cache = PersistentHashMap<Name, LOption<ProofInstInfo>>;
    if let Some(r) = s.with_state(|st| {
        Cache::cast_ref(st.proof_inst_info())
            .find(&decl_name)
            .cloned()
    }) {
        return Ok(r);
    }
    let r = mk_proof_inst_info_q(s.inner_mut(), decl_name.clone())?;
    s.state().update(|st| {
        let c = Cache::from_obj(st.proof_inst_info().clone()).insert(decl_name, r.clone());
        st.with_proof_inst_info(c.into_obj())
    });
    Ok(r)
}

/// `getProofInstInfoOfFVar? fvarId`, cached in `Sym.State.proofInstInfoFVar`.
#[lean_obj::lean_export("Lean.Meta.Sym.getProofInstInfoOfFVar?", boxed)]
pub fn get_proof_inst_info_of_fvar_q(
    s: &mut SymM<'_>,
    fvar_id: FVarId,
) -> Res<LOption<ProofInstInfo>> {
    type Cache = PersistentHashMap<FVarId, LOption<ProofInstInfo>>;
    if let Some(r) = s.with_state(|st| {
        Cache::cast_ref(st.proof_inst_info_f_var())
            .find(&fvar_id)
            .cloned()
    }) {
        return Ok(r);
    }

    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(s.inner_mut(), fvar_id.clone())?;
    let r = s
        .inner_mut()
        .forall_telescope_reducing(ty, false, false, |m, xs, _| mk_proof_inst_arg_info_q(m, xs))?;

    s.state().update(|st| {
        let c = Cache::from_obj(st.proof_inst_info_f_var().clone()).insert(fvar_id, r.clone());
        st.with_proof_inst_info_f_var(c.into_obj())
    });

    Ok(r)
}

/// `getProofInstInfoOfExpr? e`: for a constant or a free variable; `none` otherwise.
pub fn get_proof_inst_info_of_expr_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<ProofInstInfo>> {
    match e.view() {
        ExprView::Const { decl_name, .. } => get_proof_inst_info_q(s, decl_name.clone()),
        ExprView::Fvar { fvar_id } => get_proof_inst_info_of_fvar_q(s, fvar_id.clone()),
        _ => Ok(LOption::none()),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkProofInstArgInfo? xs`.
#[lean_obj::lean_export("Lean.Meta.Sym.mkProofInstArgInfo?", boxed)]
pub fn entry_mk_proof_inst_arg_info_q(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
) -> Res<LOption<ProofInstInfo>> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    mk_proof_inst_arg_info_q(m, &xs)
}

/// `getProofInstInfoOfExpr? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.getProofInstInfoOfExpr?", boxed)]
pub fn entry_get_proof_inst_info_of_expr_q(
    s: &mut SymM<'_>,
    e: Expr,
) -> Res<LOption<ProofInstInfo>> {
    get_proof_inst_info_of_expr_q(s, &e)
}
