//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/ProofInstInfo.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): which arguments of a function are proofs or instances
//! (`ProofInstInfo`), for constants and local declarations, cached in `Sym.State`, and the
//! preprocessing of types for pattern matching (`preprocessType`).
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls and slean-meta's telescopes; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use crate::eta::eta_reduce_all;
use crate::name;
use lean_containers::PersistentHashMapExt;
use lean_obj::{LArray, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::sym_m::{ProofInstArgInfo, ProofInstInfo};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;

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

/// `preprocessType type zetaReduceLHSOnly zetaDelta`: the type with reducible constants
/// unfolded, beta-reduced, zeta-reduced (only the left-hand side of an equation or `Iff`
/// under the binders, when `zetaReduceLHSOnly`) and eta-reduced.
#[allow(unreachable_code)]
pub fn preprocess_type(
    m: &mut MetaM<'_>,
    ty: Expr,
    zeta_reduce_lhs_only: bool,
    zeta_delta: bool,
) -> Res<Expr> {
    // spec 036 FR4: v4.37's `preprocessType` (instantiateMVars first; domain `have`s kept) is held
    // there: Rust callers reach its compiled original, `num? := none`.
    slean_version::if_ge_4_37! {
        return preprocess_type_v437(m, ty, zeta_reduce_lhs_only, zeta_delta, lean_types::Option::none());
    }
    let ty = crate::sym_m::entry_unfold_reducible(m, ty)?;
    let ty = slean_meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
    let ty = if zeta_reduce_lhs_only {
        let outer = ty.clone();
        m.forall_telescope(ty, false, move |m, xs, body| {
            let body = cleanup_annotations(&body);
            let xs = LArray::from_vec(xs.to_vec());
            if let Some((f, args)) = app_of_arity(&body, EQ.get(), 3) {
                let lhs = slean_meta::transform::exports::zeta_reduce(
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
                return slean_meta::binding::exports::mk_forall_fvars(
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
                let lhs = slean_meta::transform::exports::zeta_reduce(
                    m,
                    args[0].clone(),
                    zeta_delta,
                    true,
                    true,
                )?;
                let e = Expr::app(Expr::app(f.clone(), lhs), args[1].clone());
                return slean_meta::binding::exports::mk_forall_fvars(
                    m,
                    &xs,
                    e,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                );
            }
            slean_meta::transform::exports::zeta_reduce(m, outer, zeta_delta, true, true)
        })?
    } else {
        slean_meta::transform::exports::zeta_reduce(m, ty, zeta_delta, true, true)?
    };
    eta_reduce_all(m.inner_mut(), ty)
}

/// `e.cleanupAnnotations` (`match_expr`'s discriminant): `mdata` and `optParam`-like
/// annotations removed from the head.
fn cleanup_annotations(e: &Expr) -> Expr {
    slean_data::vocab::expr2::cleanup_annotations(e.clone())
}

/// `mkProofInstArgInfo? xs`: for each argument, whether it is a proof or an instance; `none`
/// when none is.
pub fn mk_proof_inst_arg_info_q(m: &mut MetaM<'_>, xs: &[Expr]) -> Res<LOption<ProofInstInfo>> {
    let mut args_info = Vec::new();
    let mut found = false;
    for x in xs {
        let ty = m.infer_type(x.clone())?;
        // v4.37's `isClass?` is monadic (spec 036 FR4).
        let is_instance = crate::is_class::is_class_m(m, &ty)?.get().is_some();
        let is_proof = slean_meta::infer_type::exports::is_prop(m, ty)?;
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
pub fn mk_proof_inst_info_q(m: &mut MetaM<'_>, decl_name: Name) -> Res<LOption<ProofInstInfo>> {
    let info = slean_core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = preprocess_type(
        m,
        slean_data::vocab::declaration::ci_type(&info),
        false,
        false,
    )?;
    m.forall_telescope_reducing(ty, false, false, |m, xs, _| mk_proof_inst_arg_info_q(m, xs))
}

/// `getProofInstInfo? declName`, cached in `Sym.State.proofInstInfo`.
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
pub fn get_proof_inst_info_of_fvar_q(
    s: &mut SymM<'_>,
    fvar_id: FVarId,
) -> Res<LOption<ProofInstInfo>> {
    slean_version::if_ge_4_36! {
        type Cache = PersistentHashMap<FVarId, LOption<ProofInstInfo>>;
        if let Some(r) = s.with_state(|st| {
            Cache::cast_ref(st.proof_inst_info_f_var())
                .find(&fvar_id)
                .cloned()
        }) {
            return Ok(r);
        }
    }
    let ty = slean_meta::meta_basic::exports::fvar_id_get_type(s.inner_mut(), fvar_id.clone())?;
    let r = s
        .inner_mut()
        .forall_telescope_reducing(ty, false, false, |m, xs, _| mk_proof_inst_arg_info_q(m, xs))?;
    slean_version::if_ge_4_36! {
        s.state().update(|st| {
            let c = Cache::from_obj(st.proof_inst_info_f_var().clone()).insert(fvar_id, r.clone());
            st.with_proof_inst_info_f_var(c.into_obj())
        });
    }
    Ok(r)
}

/// `getProofInstInfoOfExpr? e`: for a constant or a free variable; `none` otherwise.
pub fn get_proof_inst_info_of_expr_q(s: &mut SymM<'_>, e: &Expr) -> Res<LOption<ProofInstInfo>> {
    match e.view() {
        ExprView::Const { decl_name, .. } => get_proof_inst_info_q(s, decl_name.clone()),
        // v4.35 has no case for a local function (spec 036 FR4).
        ExprView::Fvar { fvar_id } if slean_version::if_else_ge_4_36!({ true } else { false }) => {
            get_proof_inst_info_of_fvar_q(s, fvar_id.clone())
        }
        _ => Ok(LOption::none()),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkProofInstArgInfo? xs`.
pub fn entry_mk_proof_inst_arg_info_q(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
) -> Res<LOption<ProofInstInfo>> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    mk_proof_inst_arg_info_q(m, &xs)
}

/// `getProofInstInfoOfExpr? e`.
pub fn entry_get_proof_inst_info_of_expr_q(
    s: &mut SymM<'_>,
    e: Expr,
) -> Res<LOption<ProofInstInfo>> {
    get_proof_inst_info_of_expr_q(s, &e)
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `preprocessType type zetaReduceLHSOnly zetaDelta num?`: v4.37's compiled original.
        fn preprocess_type_v437(m: &mut MetaM<'_>, ty0: Expr, lhs_only1: bool, zeta_delta2: bool, num3: lean_types::Option<lean_obj::Nat>) -> core::result::Result<Expr, lean_types::lean::exception::Exception> = "l_Lean_Meta_Sym_preprocessType"(ty0, lhs_only1, zeta_delta2, num3, m..4);
    }
}
