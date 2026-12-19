//! Port of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the scoped `MetaM` combinators' implementations that compiled code reaches with Lean closures
//! (`withMVarContextImp`, `withNewMCtxDepthImp`, the telescopes' `forallTelescopeReducingImp`,
//! `forallTelescopeReducingAuxAux` and `lambdaTelescopeImp`, `withLocalDeclImp`, `withLetDeclImp`
//! and `withNewFVar`), over the Rust `MetaOps` implementations, plus
//! `instantiateMVarsIfMVarApp`. The continuation is a `MetaM α` closure applied to its arguments.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, MVarId};
use lean_types::lean::local_context::LocalDeclKind;
use lean_types::prelude::*;

fn call(m: &mut MetaM<'_>, c: &Closure, args: Vec<Obj>) -> MetaResult<Obj> {
    c.call(m, args).map_err(Exception::from_obj)
}

fn telescope_k(c: &Closure) -> impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<Obj> + '_ {
    move |m, xs, body| {
        call(
            m,
            c,
            vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
        )
    }
}

fn max_of(n: Option<&Nat>) -> Option<usize> {
    n.map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize))
}

/// `withLocalDeclImp n bi type k kind`: a fresh local declaration of the given kind, its free
/// variable a local instance when its type is a class (`withNewFVar`).
pub fn with_local_decl_imp<R>(
    m: &mut MetaM<'_>,
    n: Name,
    bi: BinderInfo,
    ty: Expr,
    kind: u8,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = crate::meta::imports::local_context_mk_local_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi,
        kind,
    );
    let fvar = Expr::fvar(fvar_id);
    m.with_lctx(lctx, |m| with_new_fvar(m, fvar, ty, k))
}

/// `withNewFVar fvar fvarType k`.
pub fn with_new_fvar<R>(
    m: &mut MetaM<'_>,
    fvar: Expr,
    fvar_type: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    match m.is_class(fvar_type)? {
        Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone())),
        None => k(m, fvar),
    }
}

/// `withNewBinderInfosImp bs k`: the binder infos replaced in the local context (only).
pub fn with_new_binder_infos_imp<R>(
    m: &mut MetaM<'_>,
    bs: &[(lean_types::lean::expr::FVarId, BinderInfo)],
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let lctx = bs.iter().fold(m.lctx().clone(), |lctx, (id, bi)| {
        crate::data::vocab::local_context::lctx_set_binder_info(
            lctx,
            id.clone(),
            lean_types::lean::expr::BinderInfo::from_repr(*bi as u8),
        )
    });
    m.with_lctx(lctx, k)
}

/// `withInstImplicitAsImplicit xs k`.
pub fn with_inst_implicit_as_implicit<R>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::LocalDeclExt as _;
    let mut bs = Vec::new();
    for x in xs {
        let id = crate::data::vocab::expr::fvar_id_bang(x);
        let decl = crate::meta::imports::fvar_id_get_decl(m, id.clone())?;
        if decl.binder_info() == BinderInfo::InstImplicit {
            bs.push((id, BinderInfo::Implicit));
        }
    }
    with_new_binder_infos_imp(m, &bs, k)
}

/// `withPrimedNamesImp xs k`: the user names of `xs`' declarations get a `'`.
pub fn with_primed_names_imp<R>(
    m: &mut MetaM<'_>,
    xs: LArray<Expr>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::lean::local_context::LocalDecl;
    let xs = lean_obj::Shared::new(xs);
    let f = Closure::from_fn(1, move |mut args| {
        let decl = LocalDecl::from_obj(args.remove(0));
        let fv = Expr::fvar(decl.fvar_id().clone());
        if xs.get().iter().any(|x| *x == fv) {
            let user_name = crate::data::vocab::local_context::user_name(&decl);
            let n = slean_init::core_data::init::meta::defs::name_append_after(
                user_name,
                lean_obj::LString::new("'"),
            );
            crate::data::vocab::local_context::set_user_name(decl, n).into_obj()
        } else {
            decl.into_obj()
        }
    });
    let lctx =
        crate::data::vocab::local_context::modify_local_decls_entry(m.lctx().clone(), f.into_obj());
    m.with_lctx(lctx, k)
}

/// `withMCtxImp mctx x`: `x` under `mctx`, the metavariable context restored after (`finally`).
pub fn with_mctx_imp<R>(
    m: &mut MetaM<'_>,
    mctx: lean_types::lean::metavar_context::MetavarContext,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let saved = m.mctx().clone();
    m.set_mctx(mctx);
    let r = x(m);
    m.set_mctx(saved);
    r
}

/// `mapErrorImp x f`: an `Exception.error ref msg` from `x` becomes `.error ref (← addMessageContext
/// (f msg))`; other exceptions pass through.
pub fn map_error_imp(m: &mut MetaM<'_>, x: Obj, f: Obj) -> MetaResult<Obj> {
    use lean_types::lean::exception::{ExceptionApi as _, ExceptionView};
    let c = Closure::from_obj(x);
    let fc = Closure::from_obj(f);
    lean_obj::except::try_catch(
        m,
        |m| call(m, &c, vec![]),
        |m, ex: Exception| match ex.view() {
            ExceptionView::Error { r#ref, msg } => {
                let msg2 = lean_types::lean::message::MessageData::from_obj(
                    fc.apply(vec![msg.clone().into_obj()]),
                );
                let msg2 = crate::core::rt::trace::TraceM::add_message_context(m, msg2)?;
                Err(Exception::error(r#ref.clone(), msg2))
            }
            _ => Err(ex.clone()),
        },
    )
}

/// The compiled entries.
pub mod exports {
    /// `forallTelescopeImp type k cleanupAnnotations whnfType` (private, Basic.lean:1763):
    /// `forallTelescopeReducingAuxAux (reducing := false) (maxFVars? := none) type k
    /// cleanupAnnotations whnfType`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallTelescopeImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn forall_telescope_imp(
        m: &mut MetaM<'_>,
        ty: Expr,
        k: Obj,
        cleanup: bool,
        whnf_type: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        m.forall_telescope_aux_aux(false, None, ty, cleanup, whnf_type, telescope_k(&c))
    }
    /// `forallBoundedTelescopeImp type maxFVars? k cleanupAnnotations whnfType` (private,
    /// Basic.lean:1807): `forallTelescopeReducingAux type maxFVars? k cleanupAnnotations whnfType`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallBoundedTelescopeImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn forall_bounded_telescope_imp(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_fvars: lean_types::Option<Nat>,
        k: Obj,
        cleanup: bool,
        whnf_type: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        m.forall_telescope_reducing_aux(
            ty,
            max_of(max_fvars.get()),
            cleanup,
            whnf_type,
            telescope_k(&c),
        )
    }
    /// `fullApproxDefEqImp x` (private, Basic.lean:2306): `x` with `foApprox`, `ctxApprox`,
    /// `quasiPatternApprox` and `constApprox` set.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.fullApproxDefEqImp", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn full_approx_def_eq_imp(m: &mut MetaM<'_>, x: Obj) -> MetaResult<Obj> {
        use lean_types::lean::meta::basic::ConfigApi as _;
        let c = Closure::from_obj(x);
        crate::meta::generic::with_config_mod(
            m,
            |cfg| {
                cfg.with_fo_approx(true)
                    .with_ctx_approx(true)
                    .with_quasi_pattern_approx(true)
                    .with_const_approx(true)
            },
            |m| call(m, &c, vec![]),
        )
    }

    /// `withLocalContextImp lctx localInsts x`: `x` with both replaced (no cache reset in v4.36).
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withLocalContextImp", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_local_context_imp(
        m: &mut MetaM<'_>,
        lctx: lean_types::lean::local_context::LocalContext,
        local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
        x: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(x);
        m.with_local_context(lctx, local_insts, |m| call(m, &c, vec![]))
    }
    /// `withAuxDeclImp shortDeclName type declName k`: an auxiliary declaration for `declName`
    /// in a fresh local context entry, then `withNewFVar` (a local instance when `type` is a
    /// class).
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withAuxDeclImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_aux_decl_imp(
        m: &mut MetaM<'_>,
        short_decl_name: lean_types::init::prelude::Name,
        ty: Expr,
        decl_name: lean_types::init::prelude::Name,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let fvar_id = m.mk_fresh_fvar_id();
        let lctx = crate::data::vocab::local_context::mk_aux_decl(
            m.lctx().clone(),
            fvar_id.clone(),
            short_decl_name,
            ty.clone(),
            decl_name,
        );
        let fvar = Expr::fvar(fvar_id);
        m.with_lctx(lctx, |m| match m.is_class(ty)? {
            Some(class_name) => m.with_new_local_instance(class_name, &fvar, |m| {
                call(m, &c, vec![fvar.clone().into_obj()])
            }),
            None => call(m, &c, vec![fvar.clone().into_obj()]),
        })
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withNewBinderInfosImp", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_new_binder_infos_imp(
        m: &mut MetaM<'_>,
        bs: &LArray<
            lean_types::Prod<lean_types::lean::expr::FVarId, lean_types::Boxed<BinderInfo>>,
        >,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let bs: Vec<_> = bs
            .iter()
            .map(|p| (p.fst().clone(), p.snd().get()))
            .collect();
        super::with_new_binder_infos_imp(m, &bs, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("Lean.Meta.withInstImplicitAsImplicit", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_inst_implicit_as_implicit(
        m: &mut MetaM<'_>,
        xs: &LArray<Expr>,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::with_inst_implicit_as_implicit(m, &xs, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withPrimedNamesImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_primed_names_imp(m: &mut MetaM<'_>, xs: LArray<Expr>, k: Obj) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        super::with_primed_names_imp(m, xs, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withMCtxImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_mctx_imp(
        m: &mut MetaM<'_>,
        mctx: lean_types::lean::metavar_context::MetavarContext,
        x: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(x);
        super::with_mctx_imp(m, mctx, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("Lean.Meta.withLocalInstancesImp", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_local_instances_imp(
        m: &mut MetaM<'_>,
        decls: &lean_types::List<lean_types::lean::local_context::LocalDecl>,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let decls: Vec<_> = decls.iter().cloned().collect();
        m.with_local_instances(&decls, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withExistingLocalDeclsImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_existing_local_decls_imp(
        m: &mut MetaM<'_>,
        decls: lean_types::List<lean_types::lean::local_context::LocalDecl>,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let decls: Vec<_> = decls.iter().cloned().collect();
        m.with_existing_local_decls(&decls, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("Lean.Meta.mapErrorImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn map_error_imp(m: &mut MetaM<'_>, x: Obj, f: Obj) -> MetaResult<Obj> {
        super::map_error_imp(m, x, f)
    }
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withMVarContextImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_mvar_context_imp(m: &mut MetaM<'_>, id: MVarId, x: Obj) -> MetaResult<Obj> {
        let c = Closure::from_obj(x);
        m.with_mvar_context(&id, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withNewMCtxDepthImp", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_new_mctx_depth_imp(
        m: &mut MetaM<'_>,
        allow_level_assignments: bool,
        x: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(x);
        m.with_new_mctx_depth(allow_level_assignments, |m| call(m, &c, vec![]))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallTelescopeReducingImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn forall_telescope_reducing_imp(
        m: &mut MetaM<'_>,
        ty: Expr,
        k: Obj,
        cleanup: bool,
        whnf_type: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        m.forall_telescope_reducing(ty, cleanup, whnf_type, telescope_k(&c))
    }
    /// `forallTelescopeReducingAux type maxFVars? k cleanupAnnotations whnfType`.
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallTelescopeReducingAux", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn forall_telescope_reducing_aux(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_fvars: lean_types::Option<lean_obj::Nat>,
        k: Obj,
        cleanup: bool,
        whnf_type: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        let max = max_fvars
            .get()
            .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize));
        m.forall_telescope_reducing_aux(ty, max, cleanup, whnf_type, telescope_k(&c))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallTelescopeReducingAuxAux", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn forall_telescope_reducing_aux_aux(
        m: &mut MetaM<'_>,
        reducing: bool,
        max_fvars: lean_types::Option<Nat>,
        ty: Expr,
        k: Obj,
        cleanup: bool,
        whnf_type_if_reducing: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        m.forall_telescope_aux_aux(
            reducing,
            max_of(max_fvars.get()),
            ty,
            cleanup,
            whnf_type_if_reducing,
            telescope_k(&c),
        )
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.lambdaTelescopeImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn lambda_telescope_imp(
        m: &mut MetaM<'_>,
        e: Expr,
        consume_lambda: bool,
        consume_let: bool,
        preserve_nondep_let: bool,
        nondep_let_only: bool,
        max_fvars: &lean_types::Option<Nat>,
        k: Obj,
        cleanup: bool,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        crate::meta::imports::lambda_telescope_imp(
            m,
            e,
            consume_lambda,
            consume_let,
            preserve_nondep_let,
            nondep_let_only,
            max_of(max_fvars.get()),
            cleanup,
            telescope_k(&c),
        )
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withLocalDeclImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x2 = u8, x5 = u8))]
    pub fn with_local_decl_imp(
        m: &mut MetaM<'_>,
        n: Name,
        bi: BinderInfo,
        ty: Expr,
        k: Obj,
        kind: LocalDeclKind,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        super::with_local_decl_imp(m, n, bi, ty, kind as u8, |m, x| {
            call(m, &c, vec![x.into_obj()])
        })
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withLetDeclImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed, repr(x6 = u8))]
    pub fn with_let_decl_imp(
        m: &mut MetaM<'_>,
        n: Name,
        ty: Expr,
        val: Expr,
        k: Obj,
        nondep: bool,
        kind: LocalDeclKind,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        m.with_let_decl(n, ty, val, nondep, kind as u8, |m, x| {
            call(m, &c, vec![x.into_obj()])
        })
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.withNewFVar", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_new_fvar(
        m: &mut MetaM<'_>,
        fvar: Expr,
        fvar_type: Expr,
        k: Obj,
    ) -> MetaResult<Obj> {
        let c = Closure::from_obj(k);
        super::with_new_fvar(m, fvar, fvar_type, |m, x| call(m, &c, vec![x.into_obj()]))
    }
    #[lean_obj::lean_export("Lean.Meta.instantiateMVarsIfMVarApp", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn instantiate_mvars_if_mvar_app(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        Ok(crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, &e).into_owned())
    }
}
