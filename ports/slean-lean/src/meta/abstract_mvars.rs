//! Port of Lean v4.36.0's `src/Lean/Meta/AbstractMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `abstractMVars`, which replaces the metavariables of the
//! current depth in a term by bound variables (and their universe metavariables by
//! `_abstMVar.i` parameters) on the native engine ([`crate::meta::arena::abstract_mvars`]), and
//! `openAbstractMVarsResult`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::basic::AbstractMVarsResult;

/// `abstractMVars e levels`.
pub fn abstract_mvars(m: &mut MetaM<'_>, e: Expr, levels: bool) -> MetaResult<AbstractMVarsResult> {
    if !e.has_mvar() {
        let (params, mvars) = (LArray::from_vec(Vec::new()), LArray::from_vec(Vec::new()));
        return Ok(AbstractMVarsResult::mk(params, mvars, e));
    }
    crate::meta::arena::abstract_mvars(m, &e, levels)
}

/// `openAbstractMVarsResult a`: fresh universe metavariables for the parameters, then
/// `lambdaMetaTelescope` over the abstracted metavariables.
pub fn open_abstract_mvars_result(
    m: &mut MetaM<'_>,
    a: &AbstractMVarsResult,
) -> MetaResult<
    lean_types::Prod<
        LArray<Expr>,
        lean_types::Prod<LArray<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>, Expr>,
    >,
> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let names = a.param_names().clone();
    let us: Vec<Level> = names
        .iter()
        .map(|_| crate::meta::meta_basic::mk_fresh_level_mvar(m))
        .collect();
    let e = crate::meta::level_params::exports::instantiate_level_params_array(
        a.expr(),
        names,
        LArray::from_vec(us),
    );
    let num = lean_types::Option::some(Nat::small(a.mvars().len()));
    crate::meta::meta_telescope::exports::lambda_meta_telescope(m, &e, &num)
}

/// The compiled entries.
pub mod exports {

    use super::*;

    /// `Lean.Meta.abstractMVars`.
    #[lean_obj::lean_export("Lean.Meta.abstractMVars", boxed)]
    pub fn abstract_mvars(
        m: &mut MetaM<'_>,
        e: Expr,
        levels: bool,
    ) -> MetaResult<AbstractMVarsResult> {
        super::abstract_mvars(m, e, levels)
    }

    /// `Lean.Meta.openAbstractMVarsResult`.
    pub fn open_abstract_mvars_result(
        m: &mut MetaM<'_>,
        a: AbstractMVarsResult,
    ) -> MetaResult<
        lean_types::Prod<
            LArray<Expr>,
            lean_types::Prod<LArray<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>, Expr>,
        >,
    > {
        super::open_abstract_mvars_result(m, &a)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_meta_abstractmvars_instmonadmctxm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn p_l_lean_meta_abstractmvars_instmonadmctxm_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__1" / 2;
        pap fn p_l_statet_bind_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.AbstractMVars.instMonadMCtxM", module = "Lean.Meta.AbstractMVars")] pub c_l_lean_meta_abstractmvars_instmonadmctxm "Lean.Meta.AbstractMVars.instMonadMCtxM" = {
        let v925_x_1 = obj(p_l_lean_meta_abstractmvars_instmonadmctxm_lam_1_0());
        let v924_x_1 = obj(p_l_lean_meta_abstractmvars_instmonadmctxm_lam_0_boxed_0());
        let v923_x_1 = c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11();
        let v924_x_2 = obj(p_l_statet_get_3(boxed(0), boxed(0), v923_x_1.clone()));
        let v924_x_3 = c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11();
        let v925_x_2 = obj(p_l_statet_bind_7(boxed(0), boxed(0), v924_x_3.clone(), boxed(0), boxed(0), v924_x_2.clone(), v924_x_1.clone()));
        ctor(0, [v925_x_2.clone(), v925_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11 "Lean.Meta.AbstractMVars.instMonadMCtxM._closed_11" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v922_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v922_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v922_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v922_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v933_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v933_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v922_x_5 = ctor(0, [v933_x_2.clone(), v933_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v922_x_5.clone(), v922_x_4.clone(), v922_x_3.clone(), v922_x_2.clone(), v922_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
}
