//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Simp/Lambda.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): simplifying the body of a lambda telescope, proved by a
//! custom function extensionality theorem for all its binders at once (`mkFunextFor`).
//!
//! `simpLambda'` takes a Rust closure; its compiled entry wraps the compiled one it is given.
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::simp::simp_m::{
    Res, lambda_telescope, meta, mk_app_n, mk_const, mk_rfl_result_cd, simp, sym,
    with_fresh_transient_cache,
};
use crate::sym::sym_m::share_common;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{MetaM, SimpM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

name! {
    EQ = "Eq",
    QUOT = "Quot",
    QUOT_LIFT = "Quot.lift",
    QUOT_SOUND = "Quot.sound",
    QUOT_MK = "Quot.mk",
    CONGR_ARG = "congrArg",
    N_F = "f",
    N_G = "g",
    N_H = "h",
    N_F2 = "f'",
}

/// `BinderInfo.implicit` (`mkForallFVars`' and `mkLambdaFVars`' default
/// `binderInfoForMVars`).
const IMPLICIT: u8 = 1;

/// `mkForallFVars xs e` with its defaults.
pub(crate) fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_forall_fvars(
        m,
        xs,
        e,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(IMPLICIT),
    )
}

/// `mkLambdaFVars xs e` with its defaults.
pub(crate) fn mk_lambda_fvars(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> Res<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        xs,
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::from_repr(IMPLICIT),
    )
}

/// `mkLambda n .default t b`.
fn lam(n: &lean_types::init::prelude::Name, t: &Expr, b: Expr) -> Expr {
    Expr::lam(n.clone(), t.clone(), b, BinderInfo::Default)
}

/// `mkFunextFor xs β` (private): for `xs` the free variables `(x₁ : α₁) … (xₙ : αₙ)` and `β`
/// over them, `∀ f g, (∀ x₁ … xₙ, f x₁ … xₙ = g x₁ … xₙ) → f = g` with its proof (by `Quot`).
pub fn mk_funext_for(m: &mut MetaM<'_>, xs: &LArray<Expr>, beta: &Expr) -> Res<Expr> {
    let ty = mk_forall_fvars(m, xs, beta.clone())?;
    let v = crate::meta::infer_type::get_level(m, beta)?;
    let w = crate::meta::infer_type::get_level(m, &ty)?;
    let xs_v: Vec<Expr> = xs.iter().cloned().collect();
    m.with_local_decl(
        N_F.get().clone(),
        BinderInfo::Default,
        ty.clone(),
        |m, f| {
            m.with_local_decl(
                N_G.get().clone(),
                BinderInfo::Default,
                ty.clone(),
                |m, g| {
                    let eq = mk_app_n(
                        mk_const(EQ.get(), vec![v.clone()]),
                        vec![
                            beta.clone(),
                            mk_app_n(f.clone(), xs_v.clone()),
                            mk_app_n(g.clone(), xs_v.clone()),
                        ],
                    );
                    let h_ty = mk_forall_fvars(m, xs, eq.clone())?;
                    m.with_local_decl(N_H.get().clone(), BinderInfo::Default, h_ty, |m, h| {
                        let all_eq = mk_forall_fvars(m, xs, eq)?;
                        let eqv = mk_lambda_fvars(
                            m,
                            &LArray::from_vec(vec![f.clone(), g.clone()]),
                            all_eq,
                        )?;
                        let quot_eqv = mk_app_n(
                            mk_const(QUOT.get(), vec![w.clone()]),
                            vec![ty.clone(), eqv.clone()],
                        );
                        m.with_local_decl(
                            N_F2.get().clone(),
                            BinderInfo::Default,
                            quot_eqv.clone(),
                            |m, f2| {
                                let bvar = |i: u64| Expr::bvar(Nat::from_u64(i));
                                let lift = mk_app_n(
                                    mk_const(QUOT_LIFT.get(), vec![w.clone(), v.clone()]),
                                    vec![
                                        ty.clone(),
                                        eqv.clone(),
                                        beta.clone(),
                                        lam(N_F.get(), &ty, mk_app_n(bvar(0), xs_v.clone())),
                                        lam(
                                            N_F.get(),
                                            &ty,
                                            lam(
                                                N_G.get(),
                                                &ty,
                                                lam(
                                                    N_H.get(),
                                                    &mk_app_n(eqv.clone(), vec![bvar(1), bvar(0)]),
                                                    mk_app_n(bvar(0), xs_v.clone()),
                                                ),
                                            ),
                                        ),
                                        f2.clone(),
                                    ],
                                );
                                let mut binders = vec![f2.clone()];
                                binders.extend(xs_v.iter().cloned());
                                let extfun_app =
                                    mk_lambda_fvars(m, &LArray::from_vec(binders), lift)?;
                                let quot_sound = mk_app_n(
                                    mk_const(QUOT_SOUND.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), f.clone(), g.clone(), h.clone()],
                                );
                                let quot_mk_f = mk_app_n(
                                    mk_const(QUOT_MK.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), f.clone()],
                                );
                                let quot_mk_g = mk_app_n(
                                    mk_const(QUOT_MK.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), g.clone()],
                                );
                                let w_max = crate::data::vocab::level::mk_level_max_prime(
                                    lean_types::lean::level::Level::succ(
                                        lean_types::lean::level::Level::zero(),
                                    ),
                                    w.clone(),
                                );
                                let result = mk_app_n(
                                    mk_const(CONGR_ARG.get(), vec![w_max, w.clone()]),
                                    vec![
                                        quot_eqv,
                                        ty.clone(),
                                        quot_mk_f,
                                        quot_mk_g,
                                        extfun_app,
                                        quot_sound,
                                    ],
                                );
                                mk_lambda_fvars(
                                    m,
                                    &LArray::from_vec(vec![f.clone(), g.clone(), h.clone()]),
                                    result,
                                )
                            },
                        )
                    })
                },
            )
        },
    )
}

/// `simpLambda' simpBody e`: the body of `e`'s lambda telescope simplified by `simpBody`.
pub fn simp_lambda_prime(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    lambda_telescope(d, e, |d, xs, b| {
        with_fresh_transient_cache(d, |d| {
            let b = share_common(sym(d), b)?;
            main(d, simp_body, e, &LArray::from_vec(xs), b)
        })
    })
}

/// `simpLambda'.main xs b`.
fn main(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
    xs: &LArray<Expr>,
    b: Expr,
) -> Res<SResult> {
    let r = simp_body(d, b.clone())?;
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(mk_rfl_result_cd(context_dependent)),
        ResultView::Step {
            e_prime: b2,
            proof: h,
            context_dependent,
            ..
        } => {
            let h = mk_lambda_fvars(meta(d), xs, h.clone())?;
            let lam = mk_lambda_fvars(meta(d), xs, b2.clone())?;
            let e2 = share_common(sym(d), lam)?;
            let funext = get_funext(d, e, xs, &b)?;
            let proof = mk_app_n(funext, vec![e.clone(), e2.clone(), h]);
            Ok(SResult::step(e2, proof, false, context_dependent))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpLambda'.getFunext xs b`: the funext theorem for `e`'s type, cached.
fn get_funext(d: &mut SimpM<'_>, e: &Expr, xs: &LArray<Expr>, b: &Expr) -> Res<Expr> {
    type Funext = PersistentHashMap<ExprPtr, Expr>;
    let key = crate::meta::imports::infer_type(meta(d), e.clone())?;
    let k = ExprPtr::mk(key);
    if let Some(h) = d
        .inner()
        .with_state(|st| Funext::cast_ref(st.funext()).find(&k).cloned())
    {
        return Ok(h);
    }
    let beta = crate::meta::imports::infer_type(meta(d), b.clone())?;
    let h = mk_funext_for(meta(d), xs, &beta)?;
    d.inner_mut().state().update(|st| {
        let c = Funext::from_obj(st.funext().clone()).insert(k, h.clone());
        st.with_funext(c.into_obj())
    });
    Ok(h)
}

/// `simpLambda e` (`simpLambda' simp`).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpLambda", boxed)]
pub fn simp_lambda(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    simp_lambda_prime(d, &mut |d, b| simp(d, b), &e)
}

/// `mkFunextFor xs β` (the compiled signature's argument forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Lambda.0.Lean.Meta.Sym.Simp.mkFunextFor",
    boxed
)]
pub fn entry_mk_funext_for(m: &mut MetaM<'_>, xs: LArray<Expr>, beta: Expr) -> Res<Expr> {
    mk_funext_for(m, &xs, &beta)
}

/// `simpLambda' simpBody e` for a compiled `simpBody`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpLambda'", boxed)]
pub fn entry_simp_lambda_prime(
    d: &mut SimpM<'_>,
    simp_body: lean_obj::Obj,
    e: Expr,
) -> Res<SResult> {
    let c = simp_body;
    simp_lambda_prime(
        d,
        &mut |d, b| crate::sym::simp::simp_m::call_simproc(d, &c, b),
        &e,
    )
}
