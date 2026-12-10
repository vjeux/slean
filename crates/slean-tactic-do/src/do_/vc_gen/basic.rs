//! `Lean.Elab.Tactic.Do.VCGen.Basic` (`Lean/Elab/Tactic/Do/VCGen/Basic.lean`): the legacy
//! `mvcgen`'s `VCGenM` and its helpers: fuel, verification conditions, shareable `let`s, join
//! points and projection/beta reduction.
//!
//! Stays compiled: the initializers (trace classes, the `mvcgen.warning` option), the derived
//! `DecidableEq Fuel`, `elabConfig` (`declare_config_elab`), the join-point map accessors
//! (`withJP`, `knownJP?`, over a `TreeMap`), the monad-generic `withLocalSpecs`, the `MonadLift`
//! instance, `mkSpecContext` (built from a `simp` syntax quotation), and the `α`-polymorphic
//! combinators `ifOutOfFuel`, `liftSimpM` and `withLetDeclShared`.

use crate::name;
use crate::util::{get_app_fn, has_macro_scopes, is_app_of, mk_app_n};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
    ContextApi, Fuel, FuelApi, FuelView, StateApi,
};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
use lean_types::monad::{DoVCGenM, MetaM};
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::{get_type, throw_error};

name! {
    OF_NAT_OF_NAT = "OfNat.ofNat",
    DO_JP = "__do_jp",
    PROD = "Prod",
}

/// `burnOne`: one step of fuel spent.
pub fn burn_one(v: &mut DoVCGenM<'_>) {
    let n1 = v.with_state(|s| match s.fuel().view() {
        FuelView::Limited { n } if n.to_small() != Some(0) => Some(Nat::sub(n, &Nat::small(1))),
        _ => None,
    });
    if let Some(n1) = n1 {
        v.state().update(|s| s.with_fuel(Fuel::limited(n1)));
    }
}

/// Whether the fuel is spent (`ifOutOfFuel`'s test).
pub fn out_of_fuel(v: &DoVCGenM<'_>) -> bool {
    v.with_state(|s| matches!(s.fuel().view(), FuelView::Limited { n } if n.to_small() == Some(0)))
}

/// `mvarId.freshenLCtxUserNamesSinceIdx idx`: every user name from local index `idx` on given a
/// macro scope.
pub fn freshen_lctx_user_names_since_idx(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    idx: &Nat,
) -> MetaResult<()> {
    let Some(decl) = calls::find_mvar_decl(m, mvar_id) else {
        return throw_error(m, m!("unknown metavariable ", mvar_id.name()));
    };
    let mut lctx = decl.lctx().clone();
    let decls = lean_calls::lean::data::persistent_array::to_array(lctx.decls());
    let start = idx.to_small().unwrap_or(usize::MAX);
    for d in decls.iter().skip(start) {
        let Some(d) = d.get() else { continue };
        let (fvar_id, n) = match d.view() {
            LocalDeclView::Cdecl {
                fvar_id, user_name, ..
            }
            | LocalDeclView::Ldecl {
                fvar_id, user_name, ..
            } => (fvar_id.clone(), user_name.clone()),
            _ => unreachable!(),
        };
        if !has_macro_scopes(&n) {
            let fresh = calls::mk_fresh_user_name(m, n)?;
            lctx = calls::lctx_set_user_name(lctx, &fvar_id, fresh);
        }
    }
    // `modifyMCtx fun mctx => { mctx with decls := mctx.decls.insert mvarId { decl with lctx } }`
    let mctx = m.mctx();
    let set =
        lean_obj::closure::Closure::from_fn(1, move |_| lean_obj::Value::into_obj(lctx.clone()));
    m.set_mctx(lean_calls::lean::metavar_context::modify_expr_m_var_l_ctx(
        mctx,
        mvar_id.clone(),
        lean_obj::Value::into_obj(set),
    ));
    Ok(())
}

/// `addSubGoalAsVC goal`: `goal` recorded as an invariant hole or a verification condition.
pub fn add_sub_goal_as_vc(v: &mut DoVCGenM<'_>, goal: &MVarId) -> MetaResult<()> {
    let initial = v.ctx().initial_ctx_size().clone();
    freshen_lctx_user_names_since_idx(v.inner_mut(), goal, &initial)?;
    let ty = get_type(v.inner_mut(), goal)?;
    // Here we make `mvar` a synthetic opaque goal upon discharge failure.
    calls::set_kind(v.inner_mut(), goal, MetavarKind::SyntheticOpaque);
    let env = v.inner_mut().env();
    if lean_calls::lean::elab::tactic::r#do::attr::is_spec_invariant_type(env, &ty) {
        v.state().update(|s| {
            let invs = s.invariants().clone().push(goal.clone());
            s.with_invariants(invs)
        });
    } else {
        v.state().update(|s| {
            let vcs = s.vcs().clone().push(goal.clone());
            s.with_vcs(vcs)
        });
    }
    Ok(())
}

/// `emitVC subGoal name`: a fresh synthetic opaque goal for `subGoal`, recorded as a VC.
pub fn emit_vc(v: &mut DoVCGenM<'_>, sub_goal: &Expr, name: &Name) -> MetaResult<Expr> {
    let m =
        calls::mk_fresh_expr_synthetic_opaque_mvar(v.inner_mut(), sub_goal.clone(), name.clone())?;
    add_sub_goal_as_vc(v, &crate::util::mvar_id_bang(&m))?;
    Ok(m)
}

/// `isDuplicable e`: whether `e` is cheap enough to duplicate instead of `let`-binding it.
pub fn is_duplicable(e: &Expr) -> bool {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. }
        | ExprView::Sort { .. } => true,
        ExprView::Mdata { expr, .. } => is_duplicable(expr),
        ExprView::Proj { r#struct, .. } => is_duplicable(r#struct),
        ExprView::Lam { .. } | ExprView::ForallE { .. } | ExprView::LetE { .. } => false,
        ExprView::App { .. } => is_app_of(e, OF_NAT_OF_NAT.get()),
        _ => unreachable!(),
    }
}

/// `isJP n`: whether `n` names a `do` join point.
pub fn is_jp(n: &Name) -> bool {
    crate::util::name_eq(
        &lean_calls::init::prelude::erase_macro_scopes(n),
        DO_JP.get(),
    )
}

/// `getNumJoinParams joinTy resTy`: the number of parameters of a join point of type `joinTy`
/// returning `resTy`.
pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: &Expr, res_ty: &Expr) -> MetaResult<usize> {
    if let ExprView::Mdata { .. } = join_ty.view() {
        return get_num_join_params(m, &crate::util::consume_mdata(join_ty), res_ty);
    }
    if calls::expr_eqv(join_ty, res_ty) {
        return Ok(0);
    }
    if let ExprView::ForallE { .. } = join_ty.view() {
        let body = match crate::util::consume_mdata(join_ty).view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => unreachable!(),
        };
        return Ok(1 + get_num_join_params(m, &body, res_ty)?);
    }
    throw_error(
        m,
        m!(
            "getNumJoinParams: residual joinTy not a forall: ",
            join_ty.clone()
        ),
    )
}

/// `reduceProjBeta? e`: `e` with `Prod` projection functions and projections in head position
/// reduced and beta reduced, or `none` when nothing reduced.
pub fn reduce_proj_beta_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let f = get_app_fn(e).clone();
    let rargs = get_app_rev_args(e);
    reduce_proj_beta_go(m, None, f, rargs)
}

/// `e.getAppRevArgs`.
fn get_app_rev_args(e: &Expr) -> Vec<Expr> {
    let mut v = crate::util::get_app_args(e);
    v.reverse();
    v
}

/// `mkAppRev f revArgs`.
fn mk_app_rev(f: &Expr, rargs: &[Expr]) -> Expr {
    let args: Vec<Expr> = rargs.iter().rev().cloned().collect();
    mk_app_n(f.clone(), &args)
}

/// `reduceProjBeta?.go lastReduction f rargs`.
fn reduce_proj_beta_go(
    m: &mut MetaM<'_>,
    last_reduction: Option<Expr>,
    f: Expr,
    mut rargs: Vec<Expr>,
) -> MetaResult<Option<Expr>> {
    match f.view() {
        ExprView::Mdata { expr, .. } => reduce_proj_beta_go(m, last_reduction, expr.clone(), rargs),
        ExprView::App { r#fn, arg } => {
            rargs.push(arg.clone());
            reduce_proj_beta_go(m, last_reduction, r#fn.clone(), rargs)
        }
        ExprView::Lam { .. } => {
            if rargs.is_empty() {
                return Ok(last_reduction);
            }
            let e2 = crate::util::beta_rev(f.clone(), &rargs);
            let f2 = get_app_fn(&e2).clone();
            let r2 = get_app_rev_args(&e2);
            reduce_proj_beta_go(m, Some(e2), f2, r2)
        }
        ExprView::Const { decl_name, .. } => {
            let env = m.env();
            let s =
                lean_calls::lean::proj_fns::get_projection_structure_name_q(env, decl_name.clone());
            match s.get() {
                // only reduce fst and snd for now
                Some(n) if crate::util::name_eq(n, PROD.get()) => {
                    match slean_meta::whnf::unfold_definition_q(m, &mk_app_rev(&f, &rargs), false)?
                    {
                        Some(e2) => {
                            let f2 = get_app_fn(&e2).clone();
                            let r2 = get_app_rev_args(&e2);
                            reduce_proj_beta_go(m, last_reduction, f2, r2)
                        }
                        None => Ok(last_reduction),
                    }
                }
                _ => Ok(last_reduction),
            }
        }
        ExprView::Proj { .. } => match slean_meta::whnf::reduce_proj_q(m, &f)? {
            Some(f2) => {
                let e2 = mk_app_rev(&f2, &rargs);
                let f3 = get_app_fn(&e2).clone();
                let r3 = get_app_rev_args(&e2);
                reduce_proj_beta_go(m, Some(e2), f3, r3)
            }
            None => Ok(last_reduction),
        },
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => match reduce_proj_beta_go(m, None, body.clone(), rargs)? {
            None => Ok(last_reduction),
            Some(body2) => Ok(Some(Expr::let_e(
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                body2,
                nondep,
            ))),
        },
        _ => Ok(last_reduction),
    }
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    pub fn burn_one(v: &mut DoVCGenM<'_>) -> MetaResult<()> {
        super::burn_one(v);
        Ok(())
    }

    pub fn add_sub_goal_as_vc(v: &mut DoVCGenM<'_>, goal: MVarId) -> MetaResult<()> {
        crate::util::init();
        super::add_sub_goal_as_vc(v, &goal)
    }

    pub fn emit_vc(v: &mut DoVCGenM<'_>, sub_goal: Expr, name: Name) -> MetaResult<Expr> {
        crate::util::init();
        super::emit_vc(v, &sub_goal, &name)
    }

    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    pub fn is_jp(n: &Name) -> bool {
        super::is_jp(n)
    }

    pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: Expr, res_ty: Expr) -> MetaResult<Nat> {
        Ok(Nat::small(super::get_num_join_params(
            m, &join_ty, &res_ty,
        )?))
    }

    pub fn reduce_proj_beta_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::reduce_proj_beta_q(m, &e)?))
    }
}
