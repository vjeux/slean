//! Port of the monad-generic combinators of Lean v4.36.0's `src/Lean/Meta/Basic.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on SAFETY.md's safe API.
//!
//! Each of them runs a `MetaM` wrapper around an action of any monad `n` with
//! `[MonadControlT MetaM n] [Monad n]`: `mapMetaM f x` is `controlAt MetaM fun runInBase =>
//! f (runInBase x)`, and `map1MetaM`/`map2MetaM` do the same for a continuation. Compiled code
//! that does not specialize them passes the two instance dictionaries, so these entries build the
//! same `n α` value through them: `controlAt` is Lean's own (`liftWith f >>= restoreM`), and the
//! `MetaM` side of `f` is the Rust implementation of the wrapper (spec 002 DEC-4).
//!
//! The Lean closures built here can run on another thread, so their Lean values are captures
//! (spec 003 FR13), handed to the wrapper as `caps`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::control::basic::MonadControlT;
use lean_types::init::prelude::{Monad, Name};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclKind};
use lean_types::lean::metavar_context::{LocalInstance, MetavarContext};
use lean_types::monad::MetaFamily;
use std::sync::Arc;

/// A `MetaM` wrapper of an action: its captured Lean values, then the action to run inside.
type Wrap = Arc<
    dyn Fn(&mut MetaM<'_>, &[Obj], &dyn Fn(&mut MetaM<'_>) -> MetaResult<Obj>) -> MetaResult<Obj>
        + Send
        + Sync,
>;

/// A `MetaM` wrapper of a continuation of one argument.
type Wrap1 = Arc<
    dyn Fn(
            &mut MetaM<'_>,
            &[Obj],
            &dyn Fn(&mut MetaM<'_>, Obj) -> MetaResult<Obj>,
        ) -> MetaResult<Obj>
        + Send
        + Sync,
>;

/// A field of an instance dictionary.
pub fn dict_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance structure").field(i).clone()
}

/// `controlAt MetaM f` through the dictionaries: Lean's `controlAt` with the monad's `bind`
/// (`Monad.toBind`, the one-field `Bind` class unboxed to its function). Public for the other
/// tracks' own `map2MetaM`-style wrappers (meta-match's `forallAltTelescope'`).
pub fn control_at(ctl: &MonadControlT<Obj, Obj>, monad: &Monad<Obj>, f: Closure) -> Obj {
    slean_init::system::init::control::basic::control_at(
        ctl.clone(),
        Value::from_obj(dict_field(monad.obj(), 1)),
        f.into_obj(),
    )
}

/// Runs the Lean `MetaM` action `a`.
pub fn run(m: &mut MetaM<'_>, a: &Obj) -> MetaResult<Obj> {
    Closure::cast_ref(a)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `mapMetaM f x` with `f` the Rust wrapper `g` (its Lean values `caps`).
pub fn map_meta_m(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    x: Obj,
    caps: Vec<Obj>,
    g: Wrap,
) -> Obj {
    let mut fixed = vec![x];
    fixed.extend(caps);
    let f = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        // `fun runInBase => f (runInBase x)`: `runInBase x` is a `MetaM` action.
        let rib = Closure::from_obj(args.into_iter().next().expect("runInBase"));
        let action = rib.apply(vec![Obj::boxed(0), fcaps[0].clone()]);
        let mut acaps = vec![action];
        acaps.extend(fcaps[1..].iter().cloned());
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let action = &acaps[0];
            g(m, &acaps[1..], &|m| run(m, action)).map_err(Value::into_obj)
        })
        .into_obj()
    });
    control_at(ctl, monad, f)
}

/// `map1MetaM f k` with `f` the Rust wrapper `g` of a continuation of one argument.
pub fn map1_meta_m(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    k: Obj,
    caps: Vec<Obj>,
    g: Wrap1,
) -> Obj {
    let mut fixed = vec![k];
    fixed.extend(caps);
    let f = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        // `fun runInBase => f fun b => runInBase (k b)`.
        let rib = args.into_iter().next().expect("runInBase");
        let mut acaps = vec![rib, fcaps[0].clone()];
        acaps.extend(fcaps[1..].iter().cloned());
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let (rib, k) = (&acaps[0], &acaps[1]);
            g(m, &acaps[2..], &|m, b| {
                let kb = Closure::cast_ref(k).apply(vec![b]);
                let action = Closure::cast_ref(rib).apply(vec![Obj::boxed(0), kb]);
                run(m, &action)
            })
            .map_err(Value::into_obj)
        })
        .into_obj()
    });
    control_at(ctl, monad, f)
}

/// `withLocalDeclImp n bi type k kind` (private): a fresh free variable declared with that kind,
/// a local instance when its type is a class (`withNewFVar`).
fn with_local_decl_kind(
    m: &mut MetaM<'_>,
    n: Name,
    bi: BinderInfo,
    ty: Expr,
    kind: u8,
    k: &dyn Fn(&mut MetaM<'_>, Obj) -> MetaResult<Obj>,
) -> MetaResult<Obj> {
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
    m.with_lctx(lctx, |m| match m.is_class(ty)? {
        Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone().into_obj())),
        None => k(m, fvar.into_obj()),
    })
}

/// `withLCtx lctx localInsts x`.
#[lean_obj::lean_export("Lean.Meta.withLCtx", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
pub fn with_lctx(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: lean_obj::LArray<lean_types::lean::metavar_context::LocalInstance>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![lctx.into_obj(), local_insts.into_obj()],
        Arc::new(|m, caps, k| {
            m.with_local_context(
                LocalContext::cast_ref(&caps[0]).clone(),
                lean_obj::LArray::<LocalInstance>::cast_ref(&caps[1]).clone(),
                k,
            )
        }),
    )
}

/// `withLCtx' lctx x`: only the local context replaced.
#[lean_obj::lean_export("Lean.Meta.withLCtx'", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_lctx_prime(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lctx: lean_types::lean::local_context::LocalContext,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![lctx.into_obj()],
        Arc::new(|m, caps, k| m.with_lctx(LocalContext::cast_ref(&caps[0]).clone(), k)),
    )
}

/// `withMCtx mctx x`.
#[lean_obj::lean_export("Lean.Meta.withMCtx", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_mctx(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    mctx: lean_types::lean::metavar_context::MetavarContext,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![mctx.into_obj()],
        Arc::new(|m, caps, k| m.with_mctx(MetavarContext::cast_ref(&caps[0]).clone(), k)),
    )
}

/// `withNewMCtxDepth k allowLevelAssignments`.
#[lean_obj::lean_export("Lean.Meta.withNewMCtxDepth", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5), red_arg_boxed)]
pub fn with_new_mctx_depth(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
    allow_level_assignments: bool,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(move |m, _, k| m.with_new_mctx_depth(allow_level_assignments, k)),
    )
}

/// `withLocalInstances decls x`.
#[lean_obj::lean_export("Lean.Meta.withLocalInstances", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_local_instances(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    decls: lean_types::List<LocalDecl>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![decls.into_obj()],
        Arc::new(|m, caps, k| {
            let decls: Vec<_> = lean_types::List::<LocalDecl>::cast_ref(&caps[0])
                .iter()
                .cloned()
                .collect();
            m.with_local_instances(&decls, k)
        }),
    )
}

/// `Meta.withIncRecDepth x`.
#[lean_obj::lean_export("Lean.Meta.withIncRecDepth", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_inc_rec_depth(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| m.with_inc_rec_depth(k)),
    )
}

/// `mvarId.withContext x`.
#[lean_obj::lean_export("Lean.MVarId.withContext", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn mvar_id_with_context(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    mvar_id: lean_types::lean::expr::MVarId,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![mvar_id.into_obj()],
        Arc::new(|m, caps, k| {
            m.with_mvar_context(lean_types::lean::expr::MVarId::cast_ref(&caps[0]), k)
        }),
    )
}

/// `withNewLocalInstance className fvar x`.
#[lean_obj::lean_export("Lean.Meta.withNewLocalInstance", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
pub fn with_new_local_instance(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    class_name: Name,
    fvar: Expr,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![class_name.into_obj(), fvar.into_obj()],
        Arc::new(|m, caps, k| {
            m.with_new_local_instance(
                Name::cast_ref(&caps[0]).clone(),
                Expr::cast_ref(&caps[1]),
                k,
            )
        }),
    )
}

/// `withNewLocalInstances fvars j x`.
#[lean_obj::lean_export("Lean.Meta.withNewLocalInstances", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
pub fn with_new_local_instances(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    fvars: lean_obj::LArray<Expr>,
    j: Nat,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![fvars.into_obj(), j.into_obj()],
        Arc::new(|m, caps, k| {
            let fvars: Vec<Expr> = lean_obj::LArray::<Expr>::cast_ref(&caps[0])
                .iter()
                .cloned()
                .collect();
            let j = Nat::cast_ref(&caps[1])
                .to_small()
                .unwrap_or(usize::MAX)
                .min(fvars.len());
            m.with_new_local_instances(&fvars, j, k)
        }),
    )
}

/// `withLocalDecl name bi type k kind`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withLocalDecl", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7, x8), red_arg_boxed, repr(x5 = u8, x8 = u8))]
pub fn with_local_decl(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    name: Name,
    bi: BinderInfo,
    ty: Expr,
    k: Obj,
    kind: LocalDeclKind,
) -> Obj {
    let kind = kind as u8;
    map1_meta_m(
        &ctl,
        &monad,
        k,
        vec![name.into_obj(), ty.into_obj(), Obj::boxed(bi as usize)],
        Arc::new(move |m, caps, k| {
            let bi = binder_info_of(&caps[2]);
            with_local_decl_kind(
                m,
                Name::cast_ref(&caps[0]).clone(),
                bi,
                Expr::cast_ref(&caps[1]).clone(),
                kind,
                k,
            )
        }),
    )
}

/// `withLocalDeclD name type k` (`withLocalDecl name .default type k`).
#[lean_obj::lean_export("Lean.Meta.withLocalDeclD", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
pub fn with_local_decl_d(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    name: Name,
    ty: Expr,
    k: Obj,
) -> Obj {
    with_local_decl(
        ctl,
        monad,
        name,
        BinderInfo::Default,
        ty,
        k,
        LocalDeclKind::Default,
    )
}

/// `withLetDecl name type val k nondep kind`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withLetDecl", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7, x8, x9), red_arg_boxed, repr(x9 = u8))]
pub fn with_let_decl(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    name: Name,
    ty: Expr,
    val: Expr,
    k: Obj,
    nondep: bool,
    kind: LocalDeclKind,
) -> Obj {
    let kind = kind as u8;
    map1_meta_m(
        &ctl,
        &monad,
        k,
        vec![name.into_obj(), ty.into_obj(), val.into_obj()],
        Arc::new(move |m, caps, k| {
            m.with_let_decl(
                Name::cast_ref(&caps[0]).clone(),
                Expr::cast_ref(&caps[1]).clone(),
                Expr::cast_ref(&caps[2]).clone(),
                nondep,
                kind,
                |m, x| k(m, x.into_obj()),
            )
        }),
    )
}

/// A boxed `BinderInfo` capture.
fn binder_info_of(o: &Obj) -> BinderInfo {
    match o.unbox() {
        Some(1) => BinderInfo::Implicit,
        Some(2) => BinderInfo::StrictImplicit,
        Some(3) => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}

/// `withReader f x` on the `MetaM` context.
fn with_ctx_mod<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::meta::basic::Context) -> lean_types::lean::meta::basic::Context,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    let ctx = f(crate::core::rt::core_m::copy_of(m.context()));
    m.with_meta_ctx(&ctx, k)
}

/// `withConfig f x` with `f` a Rust update of the configuration: `{ ctx with keyedConfig :=
/// { config := f ctx.config } }` (the key recomputed).
pub(crate) fn with_config_mod<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::meta::basic::Config) -> lean_types::lean::meta::basic::Config,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
    with_ctx_mod(
        m,
        |ctx| {
            let cfg = f(ctx.keyed_config().config().clone());
            ctx.with_keyed_config(crate::meta::imports::config_to_config_with_key(cfg))
        },
        k,
    )
}

/// `withTransparency mode x`.
#[lean_obj::lean_export("Lean.Meta.withTransparency", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5), red_arg_boxed, repr(x4 = u8))]
pub fn with_transparency(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    mode: lean_types::init::meta_types::TransparencyMode,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(move |m, _, k| m.with_transparency(mode, k)),
    )
}

/// `withDefault x`.
#[lean_obj::lean_export("Lean.Meta.withDefault", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_default(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Default,
        x,
    )
}

/// `withReducible x`.
#[lean_obj::lean_export("Lean.Meta.withReducible", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_reducible(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Reducible,
        x,
    )
}

/// `withReducibleAndInstances x`.
#[lean_obj::lean_export("Lean.Meta.withReducibleAndInstances", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_reducible_and_instances(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Instances,
        x,
    )
}

/// `withImplicit x`.
#[lean_obj::lean_export("Lean.Meta.withImplicit", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_implicit(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Implicit,
        x,
    )
}

/// `withAtLeastTransparency mode x`.
#[lean_obj::lean_export("Lean.Meta.withAtLeastTransparency", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5), red_arg_boxed, repr(x4 = u8))]
pub fn with_at_least_transparency(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    mode: lean_types::init::meta_types::TransparencyMode,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(move |m, _, k| crate::meta::imports::with_at_least_transparency(m, mode, k)),
    )
}

/// `withConfig f x` (`f` a Lean `Config → Config`).
#[lean_obj::lean_export("Lean.Meta.withConfig", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_config(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![f],
        Arc::new(|m, caps, k| {
            let f = Closure::cast_ref(&caps[0]);
            with_config_mod(
                m,
                |cfg| lean_types::lean::meta::basic::Config::from_obj(f.apply1(cfg.into_obj())),
                k,
            )
        }),
    )
}

/// `withConfigWithKey c x`: `c`'s configuration, its key recomputed.
#[lean_obj::lean_export("Lean.Meta.withConfigWithKey", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_config_with_key(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    c: lean_types::lean::meta::basic::ConfigWithKey,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![c.into_obj()],
        Arc::new(|m, caps, k| {
            use lean_types::lean::meta::basic::ConfigWithKeyApi as _;
            let c = lean_types::lean::meta::basic::ConfigWithKey::cast_ref(&caps[0]);
            with_config_mod(m, |_| c.config().clone(), k)
        }),
    )
}

/// `withoutProofIrrelevance x`.
#[lean_obj::lean_export("Lean.Meta.withoutProofIrrelevance", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn without_proof_irrelevance(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ConfigApi as _;
            with_config_mod(m, |c| c.with_proof_irrelevance(false), k)
        }),
    )
}

/// `withAssignableSyntheticOpaque x`.
#[lean_obj::lean_export("Lean.Meta.withAssignableSyntheticOpaque", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_assignable_synthetic_opaque(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ConfigApi as _;
            with_config_mod(m, |c| c.with_assign_synthetic_opaque(true), k)
        }),
    )
}

/// `approxDefEq x`: `foApprox`, `ctxApprox` and `quasiPatternApprox` on.
#[lean_obj::lean_export("Lean.Meta.approxDefEq", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn approx_def_eq(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ConfigApi as _;
            with_config_mod(
                m,
                |c| {
                    c.with_fo_approx(true)
                        .with_ctx_approx(true)
                        .with_quasi_pattern_approx(true)
                },
                k,
            )
        }),
    )
}

/// `fullApproxDefEq x`: `approxDefEq`'s approximations and `constApprox`.
#[lean_obj::lean_export("Lean.Meta.fullApproxDefEq", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn full_approx_def_eq(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ConfigApi as _;
            with_config_mod(
                m,
                |c| {
                    c.with_fo_approx(true)
                        .with_ctx_approx(true)
                        .with_quasi_pattern_approx(true)
                        .with_const_approx(true)
                },
                k,
            )
        }),
    )
}

/// `withTrackingZetaDelta x`.
#[lean_obj::lean_export("Lean.Meta.withTrackingZetaDelta", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_tracking_zeta_delta(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| crate::meta::closure::with_tracking_zeta_delta(m, k)),
    )
}

/// The cache, put back after `k` whatever happens.
fn keeping_cache(
    m: &mut MetaM<'_>,
    fresh: bool,
    k: &dyn Fn(&mut MetaM<'_>) -> MetaResult<Obj>,
) -> MetaResult<Obj> {
    use lean_types::lean::meta::basic::StateApi as _;
    let saved = m.with_state(|s| s.cache().clone());
    if fresh {
        let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone();
        m.state().update(|s| s.with_cache(empty));
    }
    let r = k(m);
    m.state().update(|s| s.with_cache(saved));
    r
}

/// `withFreshCache x`: an empty cache, the old one put back.
#[lean_obj::lean_export("Lean.Meta.withFreshCache", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_fresh_cache(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| keeping_cache(m, true, k)),
    )
}

/// `savingCache x`: the cache put back.
#[lean_obj::lean_export("Lean.Meta.savingCache", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn saving_cache(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| keeping_cache(m, false, k)),
    )
}

/// `withCanUnfoldPred p x`.
#[lean_obj::lean_export("Lean.Meta.withCanUnfoldPred", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_can_unfold_pred(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    p: Obj,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![p],
        Arc::new(|m, caps, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            let p = caps[0].clone();
            with_ctx_mod(
                m,
                |ctx| ctx.with_custom_can_unfold_predicate_q(lean_types::Option::some(p)),
                k,
            )
        }),
    )
}

/// `withCanUnfoldAtMatcherPred x`.
#[lean_obj::lean_export("Lean.Meta.withCanUnfoldAtMatcherPred", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_can_unfold_at_matcher_pred(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            with_ctx_mod(
                m,
                |ctx| {
                    let kc = crate::meta::basic_state::exports::config_with_key_with_can_unfold_at_matcher_pred(
                        ctx.keyed_config().clone(),
                    );

                    ctx.with_custom_can_unfold_predicate_q(lean_types::Option::none())
                        .with_keyed_config(kc)
                },
                k,
            )
        }),
    )
}

/// `withIncSynthPending x`.
#[lean_obj::lean_export("Lean.Meta.withIncSynthPending", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_inc_synth_pending(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            with_ctx_mod(
                m,
                |ctx| {
                    let d = ctx.synth_pending_depth().add(&Nat::small(1));
                    ctx.with_synth_pending_depth(d)
                },
                k,
            )
        }),
    )
}

/// `withInTypeClassResolution x`.
#[lean_obj::lean_export("Lean.Meta.withInTypeClassResolution", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn with_in_type_class_resolution(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            with_ctx_mod(m, |ctx| ctx.with_in_type_class_resolution(true), k)
        }),
    )
}

/// `mapMetaM f x` with `f` a Lean `∀ {α}, MetaM α → MetaM α`.
#[lean_obj::lean_export("Lean.Meta.mapMetaM", erased = [0, 4], red_arg(x1, x2, x3, x5))]
pub fn map_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, x: Obj) -> Obj {
    let g = Closure::from_fn_with(vec![f, x], 1, |caps, args| {
        let rib = Closure::from_obj(args.into_iter().next().expect("runInBase"));
        let action = rib.apply(vec![Obj::boxed(0), caps[1].clone()]);
        Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0), action])
    });
    control_at(&ctl, &monad, g)
}

/// `map{1,2,3}MetaM f k`: `fun runInBase => f fun b.. => runInBase (k b..)`.
fn map_n_meta_m(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    f: Obj,
    k: Obj,
    arity: usize,
) -> Obj {
    let g = Closure::from_fn_with(vec![f, k], 1, move |caps, args| {
        let rib = args.into_iter().next().expect("runInBase");
        let kk = Closure::from_fn_with(vec![rib, caps[1].clone()], arity, |caps, bs| {
            let kb = Closure::cast_ref(&caps[1]).apply(bs);
            Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0), kb])
        });
        Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0), kk.into_obj()])
    });
    control_at(ctl, monad, g)
}

/// `map1MetaM f k`.
#[lean_obj::lean_export("Lean.Meta.map1MetaM", erased = [0, 1, 5], red_arg(x2, x3, x4, x6))]
pub fn map1_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, k: Obj) -> Obj {
    map_n_meta_m(&ctl, &monad, f, k, 1)
}

/// `map2MetaM f k`.
#[lean_obj::lean_export("Lean.Meta.map2MetaM", erased = [0, 1, 2, 6], red_arg(x3, x4, x5, x7))]
pub fn map2_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, k: Obj) -> Obj {
    map_n_meta_m(&ctl, &monad, f, k, 2)
}

/// `map3MetaM f k`.
#[lean_obj::lean_export("Lean.Meta.map3MetaM", erased = [0, 1, 2, 3, 7], red_arg(x4, x5, x6, x8))]
pub fn map3_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, k: Obj) -> Obj {
    map_n_meta_m(&ctl, &monad, f, k, 3)
}

/// `controlAt MetaM fun runInBase => body (runInBase x) caps` with `body` a `MetaM` action built
/// from the Lean action `runInBase x` (a `mapMetaM` whose wrapper needs the action itself).
fn control_at_action(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    xs: Vec<Obj>,
    caps: Vec<Obj>,
    body: fn(&mut MetaM<'_>, &[Obj], &[Obj]) -> MetaResult<Obj>,
) -> Obj {
    let n = xs.len();
    let mut fixed = xs;
    fixed.extend(caps);
    let g = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        let rib = Closure::from_obj(args.into_iter().next().expect("runInBase"));
        let mut acaps: Vec<Obj> = fcaps[..n]
            .iter()
            .map(|x| rib.apply(vec![Obj::boxed(0), x.clone()]))
            .collect();
        acaps.extend(fcaps[n..].iter().cloned());
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            body(m, &acaps[..n], &acaps[n..]).map_err(Value::into_obj)
        })
        .into_obj()
    });
    control_at(ctl, monad, g)
}

/// `mapError x f`: `mapErrorImp (runInBase x) f`.
#[lean_obj::lean_export("Lean.Meta.mapError", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn map_error(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj, f: Obj) -> Obj {
    control_at_action(&ctl, &monad, vec![x], vec![f], |m, xs, caps| {
        crate::meta::scoped::map_error_imp(m, xs[0].clone(), caps[0].clone())
    })
}

/// `prependError msg x`: `mapError x fun e => m!"{msg}{indentD e}"`.
#[lean_obj::lean_export("Lean.Meta.prependError", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn prepend_error(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    msg: lean_types::lean::message::MessageData,
    x: Obj,
) -> Obj {
    let f = Closure::from_fn_with(vec![msg.into_obj()], 1, |caps, args| {
        let e = lean_types::lean::message::MessageData::from_obj(
            args.into_iter().next().expect("the error"),
        );
        let msg = lean_types::lean::message::MessageData::cast_ref(&caps[0]).clone();
        crate::m!(msg, crate::core::rt::message::indent_d(e)).into_obj()
    });
    map_error(ctl, monad, x, f.into_obj())
}

/// `orelseMergeErrorsImp x y mergeRef mergeMsg` (private): `y` after an error of `x` (the
/// environment and metavariable context put back), both errors merged when `y` fails too;
/// other exceptions pass through.
fn orelse_merge_errors_imp(
    m: &mut MetaM<'_>,
    x: &Obj,
    y: &Obj,
    merge_ref: &Obj,
    merge_msg: &Obj,
) -> MetaResult<Obj> {
    use lean_types::lean::exception::{ExceptionApi as _, ExceptionView};
    let env = m.env();
    let mctx = m.mctx();
    lean_obj::except::try_catch(
        m,
        |m| run(m, x),
        |m, ex: Exception| {
            crate::meta::imports::meta_modify_env(m, |_| env.clone());
            m.set_mctx(mctx.clone());
            let ExceptionView::Error {
                r#ref: ref1,
                msg: m1,
            } = ex.view()
            else {
                return Err(ex.clone());
            };
            let (ref1, m1) = (ref1.clone(), m1.clone());
            lean_obj::except::try_catch(
                m,
                |m| run(m, y),
                |_, ex2: Exception| match ex2.view() {
                    ExceptionView::Error {
                        r#ref: ref2,
                        msg: m2,
                    } => {
                        let r = Closure::cast_ref(merge_ref)
                            .apply(vec![ref1.clone().into_obj(), ref2.clone().into_obj()]);
                        let msg = Closure::cast_ref(merge_msg)
                            .apply(vec![m1.clone().into_obj(), m2.clone().into_obj()]);
                        Err(Exception::error(Value::from_obj(r), Value::from_obj(msg)))
                    }
                    _ => Err(ex2.clone()),
                },
            )
        },
    )
}

/// `orelseMergeErrors x y mergeRef mergeMsg`.
#[lean_obj::lean_export("Lean.Meta.orelseMergeErrors", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
pub fn orelse_merge_errors(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    x: Obj,
    y: Obj,
    merge_ref: Obj,
    merge_msg: Obj,
) -> Obj {
    control_at_action(
        &ctl,
        &monad,
        vec![x, y],
        vec![merge_ref, merge_msg],
        |m, xs, caps| orelse_merge_errors_imp(m, &xs[0], &xs[1], &caps[0], &caps[1]),
    )
}

/// `liftMetaM x`: `liftM x` through the `MonadLiftT MetaM m` dictionary (a one-field class,
/// unboxed to its `monadLift`).
#[lean_obj::lean_export("Lean.Meta.liftMetaM", erased = [0, 1], red_arg(x2, x3))]
pub fn lift_meta_m(lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
    Closure::from_obj(lift.into_obj()).apply(vec![Obj::boxed(0), x])
}

/// A `MetaM` wrapper of a continuation of a telescope's free variables and body.
type Wrap2 = Arc<
    dyn Fn(
            &mut MetaM<'_>,
            &[Obj],
            &dyn Fn(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<Obj>,
        ) -> MetaResult<Obj>
        + Send
        + Sync,
>;

/// `map2MetaM f k` with `f` the Rust wrapper `g` of a telescope continuation (`k xs b` gets the
/// free variables as an array).
pub fn map2_meta_m(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    k: Obj,
    caps: Vec<Obj>,
    g: Wrap2,
) -> Obj {
    let mut fixed = vec![k];
    fixed.extend(caps);
    let f = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        // `fun runInBase => f fun xs b => runInBase (k xs b)`.
        let rib = args.into_iter().next().expect("runInBase");
        let mut acaps = vec![rib, fcaps[0].clone()];
        acaps.extend(fcaps[1..].iter().cloned());
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let (rib, k) = (&acaps[0], &acaps[1]);
            g(m, &acaps[2..], &|m, xs, b| {
                let xs = lean_obj::LArray::from_vec(xs.to_vec());
                let kb = Closure::cast_ref(k).apply(vec![xs.into_obj(), b.into_obj()]);
                let action = Closure::cast_ref(rib).apply(vec![Obj::boxed(0), kb]);
                run(m, &action)
            })
            .map_err(Value::into_obj)
        })
        .into_obj()
    });
    control_at(ctl, monad, f)
}

/// An `Option Nat` bound as Rust's.
fn max_fvars_of(o: &lean_types::Option<Nat>) -> Option<usize> {
    o.get().map(|n| n.to_small().unwrap_or(usize::MAX))
}

/// `forallTelescope type k cleanupAnnotations`.
#[lean_obj::lean_export("Lean.Meta.forallTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6), red_arg_boxed)]
pub fn forall_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    ty: Expr,
    k: Obj,
    cleanup: bool,
) -> Obj {
    map2_meta_m(
        &ctl,
        &monad,
        k,
        vec![ty.into_obj()],
        Arc::new(move |m, caps, k| {
            m.forall_telescope(Expr::cast_ref(&caps[0]).clone(), cleanup, k)
        }),
    )
}

/// `forallTelescopeReducing type k cleanupAnnotations whnfType`.
#[lean_obj::lean_export("Lean.Meta.forallTelescopeReducing", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7), red_arg_boxed)]
pub fn forall_telescope_reducing(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    ty: Expr,
    k: Obj,
    cleanup: bool,
    whnf_type: bool,
) -> Obj {
    map2_meta_m(
        &ctl,
        &monad,
        k,
        vec![ty.into_obj()],
        Arc::new(move |m, caps, k| {
            m.forall_telescope_reducing(Expr::cast_ref(&caps[0]).clone(), cleanup, whnf_type, k)
        }),
    )
}

/// `forallBoundedTelescope type maxFVars? k cleanupAnnotations whnfType`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.forallBoundedTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn forall_bounded_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    ty: Expr,
    max_fvars: lean_types::Option<Nat>,
    k: Obj,
    cleanup: bool,
    whnf_type: bool,
) -> Obj {
    let max = max_fvars_of(&max_fvars);
    map2_meta_m(
        &ctl,
        &monad,
        k,
        vec![ty.into_obj()],
        Arc::new(move |m, caps, k| {
            m.forall_telescope_reducing_aux(
                Expr::cast_ref(&caps[0]).clone(),
                max,
                cleanup,
                whnf_type,
                k,
            )
        }),
    )
}

/// `lambdaTelescopeImp e consumeLambda consumeLet preserveNondepLet nondepLetOnly maxFVars? k
/// cleanupAnnotations` over a telescope continuation.
#[allow(clippy::too_many_arguments)]
fn lambda_telescope_with(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    k: Obj,
    consume_lambda: bool,
    consume_let: bool,
    preserve_nondep_let: bool,
    nondep_let_only: bool,
    max_fvars: Option<usize>,
    cleanup: bool,
) -> Obj {
    map2_meta_m(
        &ctl,
        &monad,
        k,
        vec![e.into_obj()],
        Arc::new(move |m, caps, k| {
            crate::meta::imports::lambda_telescope_imp(
                m,
                Expr::cast_ref(&caps[0]).clone(),
                consume_lambda,
                consume_let,
                preserve_nondep_let,
                nondep_let_only,
                max_fvars,
                cleanup,
                k,
            )
        }),
    )
}

/// `lambdaTelescope e k cleanupAnnotations`.
#[lean_obj::lean_export("Lean.Meta.lambdaTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6), red_arg_boxed)]
pub fn lambda_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
) -> Obj {
    lambda_telescope_with(ctl, monad, e, k, true, false, true, false, None, cleanup)
}

/// `lambdaBoundedTelescope e maxFVars k cleanupAnnotations`.
#[lean_obj::lean_export("Lean.Meta.lambdaBoundedTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7), red_arg_boxed)]
pub fn lambda_bounded_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    max_fvars: Nat,
    k: Obj,
    cleanup: bool,
) -> Obj {
    let max = Some(max_fvars.to_small().unwrap_or(usize::MAX));
    lambda_telescope_with(ctl, monad, e, k, true, false, true, false, max, cleanup)
}

/// `lambdaLetTelescope e k cleanupAnnotations preserveNondepLet`.
#[lean_obj::lean_export("Lean.Meta.lambdaLetTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7), red_arg_boxed)]
pub fn lambda_let_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
    preserve_nondep_let: bool,
) -> Obj {
    lambda_telescope_with(
        ctl,
        monad,
        e,
        k,
        true,
        true,
        preserve_nondep_let,
        false,
        None,
        cleanup,
    )
}

/// `letTelescope e k cleanupAnnotations preserveNondepLet nondepLetOnly`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.letTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn let_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
    preserve_nondep_let: bool,
    nondep_let_only: bool,
) -> Obj {
    lambda_telescope_with(
        ctl,
        monad,
        e,
        k,
        false,
        true,
        preserve_nondep_let,
        nondep_let_only,
        None,
        cleanup,
    )
}

/// `letBoundedTelescope e maxFVars? k cleanupAnnotations preserveNondepLet nondepLetOnly`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.letBoundedTelescope", erased = [0, 3], boxed, red_arg(x1, x2, x4, x5, x6, x7, x8, x9), red_arg_boxed)]
pub fn let_bounded_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    max_fvars: lean_types::Option<Nat>,
    k: Obj,
    cleanup: bool,
    preserve_nondep_let: bool,
    nondep_let_only: bool,
) -> Obj {
    let max = max_fvars_of(&max_fvars);
    lambda_telescope_with(
        ctl,
        monad,
        e,
        k,
        false,
        true,
        preserve_nondep_let,
        nondep_let_only,
        max,
        cleanup,
    )
}

/// `do f (← kx)` in `n`: `bind kx fun b => monadLift (f b)`, with `f b` the `MetaM` action
/// `meta` builds from `b` (its captures `caps` first).
fn bind_lift(
    monad: &Monad<Obj>,
    lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    kx: Obj,
    caps: Vec<Obj>,
    meta: fn(&mut MetaM<'_>, &[Obj], Expr) -> MetaResult<Expr>,
) -> Obj {
    let mut fixed = vec![lift.obj().clone()];
    fixed.extend(caps);
    let cont = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        let b = args.into_iter().next().expect("the continuation's value");
        let mut acaps = vec![b];
        acaps.extend(fcaps[1..].iter().cloned());
        let action = Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            meta(m, &acaps[1..], Expr::cast_ref(&acaps[0]).clone())
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        });
        Closure::cast_ref(&fcaps[0]).apply(vec![Obj::boxed(0), action.into_obj()])
    });
    Closure::from_obj(dict_field(monad.obj(), 1)).apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        kx,
        cont.into_obj(),
    ])
}

/// `mkLetFVars xs b (usedLetOnly) (generalizeNondepLet := false)` (`caps`: `xs`, `usedLetOnly`).
fn mk_let_fvars_cap(m: &mut MetaM<'_>, caps: &[Obj], b: Expr) -> MetaResult<Expr> {
    crate::meta::binding::exports::mk_let_fvars(
        m,
        lean_obj::LArray::<Expr>::cast_ref(&caps[0]),
        b,
        caps[1].unbox() == Some(1),
        false,
        BinderInfo::Implicit,
    )
}

/// `mkLambdaFVars xs b (usedLetOnly) (generalizeNondepLet := false)`.
fn mk_lambda_fvars_cap(m: &mut MetaM<'_>, caps: &[Obj], b: Expr) -> MetaResult<Expr> {
    crate::meta::binding::mk_lambda_fvars(
        m,
        lean_obj::LArray::<Expr>::cast_ref(&caps[0]),
        b,
        false,
        caps[1].unbox() == Some(1),
        false,
        false,
        BinderInfo::Implicit,
    )
}

/// `b.replaceFVarsM xs vs`.
fn replace_fvars_cap(m: &mut MetaM<'_>, caps: &[Obj], b: Expr) -> MetaResult<Expr> {
    crate::meta::basic_misc::replace_fvars_m(
        m,
        b,
        lean_obj::LArray::<Expr>::cast_ref(&caps[0]),
        lean_obj::LArray::<Expr>::cast_ref(&caps[1]),
    )
}

/// `mapLetDecl name type val k nondep kind usedLetOnly`: `withLetDecl` whose continuation
/// abstracts the new variable out of `k x` with `mkLetFVars`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.mapLetDecl", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10), red_arg_boxed, repr(x9 = u8))]
pub fn map_let_decl(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    name: Name,
    ty: Expr,
    val: Expr,
    k: Obj,
    nondep: bool,
    kind: LocalDeclKind,
    used_let_only: bool,
) -> Obj {
    let kk = Closure::from_fn_with(
        vec![k, monad.clone().into_obj(), lift.into_obj()],
        1,
        move |caps, args| {
            let x = args.into_iter().next().expect("the new variable");
            let kx = Closure::cast_ref(&caps[0]).apply(vec![x.clone()]);
            let xs = lean_obj::LArray::from_vec(vec![Expr::from_obj(x)]);
            bind_lift(
                Monad::cast_ref(&caps[1]),
                lean_types::init::prelude::MonadLiftT::cast_ref(&caps[2]),
                kx,
                vec![xs.into_obj(), Obj::boxed(used_let_only as usize)],
                mk_let_fvars_cap,
            )
        },
    );
    with_let_decl(ctl, monad, name, ty, val, kk.into_obj(), nondep, kind)
}

/// `mapLetDeclZeta name type rhs k nondep kind`: `withLetDecl` whose continuation replaces the
/// new variable by `rhs` in `k x`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.mapLetDeclZeta", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9), red_arg_boxed, repr(x9 = u8))]
pub fn map_let_decl_zeta(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    name: Name,
    ty: Expr,
    rhs: Expr,
    k: Obj,
    nondep: bool,
    kind: LocalDeclKind,
) -> Obj {
    let kk = Closure::from_fn_with(
        vec![
            k,
            monad.clone().into_obj(),
            lift.into_obj(),
            rhs.clone().into_obj(),
        ],
        1,
        |caps, args| {
            let x = args.into_iter().next().expect("the new variable");
            let kx = Closure::cast_ref(&caps[0]).apply(vec![x.clone()]);
            let xs = lean_obj::LArray::from_vec(vec![Expr::from_obj(x)]);
            let vs = lean_obj::LArray::from_vec(vec![Expr::cast_ref(&caps[3]).clone()]);
            bind_lift(
                Monad::cast_ref(&caps[1]),
                lean_types::init::prelude::MonadLiftT::cast_ref(&caps[2]),
                kx,
                vec![xs.into_obj(), vs.into_obj()],
                replace_fvars_cap,
            )
        },
    );
    with_let_decl(ctl, monad, name, ty, rhs, kk.into_obj(), nondep, kind)
}

/// The continuation `fun xs b => do rebuild xs (← k xs b)` of the map-telescopes.
fn rebuild_telescope_k(
    monad: &Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    k: Obj,
    used_let_only: bool,
    rebuild: fn(&mut MetaM<'_>, &[Obj], Expr) -> MetaResult<Expr>,
) -> Obj {
    Closure::from_fn_with(
        vec![k, monad.clone().into_obj(), lift.into_obj()],
        2,
        move |caps, args| {
            let mut args = args.into_iter();
            let xs = args.next().expect("the telescope's variables");
            let b = args.next().expect("the telescope's body");
            let kxb = Closure::cast_ref(&caps[0]).apply(vec![xs.clone(), b]);
            bind_lift(
                Monad::cast_ref(&caps[1]),
                lean_types::init::prelude::MonadLiftT::cast_ref(&caps[2]),
                kxb,
                vec![xs, Obj::boxed(used_let_only as usize)],
                rebuild,
            )
        },
    )
    .into_obj()
}

/// `mapLetTelescope e k cleanupAnnotations preserveNondepLet nondepLetOnly usedLetOnly`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.mapLetTelescope", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9), red_arg_boxed)]
pub fn map_let_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
    preserve_nondep_let: bool,
    nondep_let_only: bool,
    used_let_only: bool,
) -> Obj {
    let kk = rebuild_telescope_k(&monad, lift, k, used_let_only, mk_let_fvars_cap);
    let_telescope(
        ctl,
        monad,
        e,
        kk,
        cleanup,
        preserve_nondep_let,
        nondep_let_only,
    )
}

/// `mapLambdaLetTelescope e k cleanupAnnotations preserveNondepLet usedLetOnly`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.mapLambdaLetTelescope", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn map_lambda_let_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
    preserve_nondep_let: bool,
    used_let_only: bool,
) -> Obj {
    let kk = rebuild_telescope_k(&monad, lift, k, used_let_only, mk_lambda_fvars_cap);
    lambda_let_telescope(ctl, monad, e, kk, cleanup, preserve_nondep_let)
}

/// `bind x f` through a `Monad` dictionary.
pub fn monad_bind(monad: &Monad<Obj>, x: Obj, f: Closure) -> Obj {
    Closure::from_obj(dict_field(monad.obj(), 1)).apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        x,
        f.into_obj(),
    ])
}

/// `pure a` through a `Monad` dictionary (`toApplicative.toPure`, a one-field class).
pub fn monad_pure(monad: &Monad<Obj>, a: Obj) -> Obj {
    Closure::from_obj(dict_field(&dict_field(monad.obj(), 0), 1)).apply(vec![Obj::boxed(0), a])
}

/// `monadLift x` through a `MonadLiftT MetaM n` dictionary.
fn lift_meta(lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
    Closure::cast_ref(lift.obj()).apply(vec![Obj::boxed(0), x])
}

/// `map1MetaM (fun k => imp k) k` where `imp` takes the `MetaM` continuation as a Lean value
/// (`fun b => runInBase (k b)`).
fn map1_meta_m_obj(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    k: Obj,
    caps: Vec<Obj>,
    imp: fn(&mut MetaM<'_>, &[Obj], Obj) -> MetaResult<Obj>,
) -> Obj {
    let mut fixed = vec![k];
    fixed.extend(caps);
    let f = Closure::from_fn_with(fixed, 1, move |fcaps, args| {
        let rib = args.into_iter().next().expect("runInBase");
        let kk = Closure::from_fn_with(vec![rib, fcaps[0].clone()], 1, |caps, bs| {
            let kb = Closure::cast_ref(&caps[1]).apply(bs);
            Closure::cast_ref(&caps[0]).apply(vec![Obj::boxed(0), kb])
        });
        let mut acaps = vec![kk.into_obj()];
        acaps.extend(fcaps[1..].iter().cloned());
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            imp(m, &acaps[1..], acaps[0].clone()).map_err(Value::into_obj)
        })
        .into_obj()
    });
    control_at(ctl, monad, f)
}

/// `withAuxDecl shortDeclName type declName k`.
#[lean_obj::lean_export("Lean.Meta.withAuxDecl", erased = [0, 3], red_arg(x1, x2, x4, x5, x6, x7))]
pub fn with_aux_decl(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    short_decl_name: Name,
    ty: Expr,
    decl_name: Name,
    k: Obj,
) -> Obj {
    map1_meta_m_obj(
        &ctl,
        &monad,
        k,
        vec![
            short_decl_name.into_obj(),
            ty.into_obj(),
            decl_name.into_obj(),
        ],
        |m, caps, kk| {
            crate::meta::scoped::exports::with_aux_decl_imp(
                m,
                Name::cast_ref(&caps[0]).clone(),
                Expr::cast_ref(&caps[1]).clone(),
                Name::cast_ref(&caps[2]).clone(),
                kk,
            )
        },
    )
}

/// `withExistingLocalDecls decls x`.
#[lean_obj::lean_export("Lean.Meta.withExistingLocalDecls", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_existing_local_decls(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    decls: lean_types::List<LocalDecl>,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![decls.into_obj()],
        Arc::new(|m, caps, k| {
            let decls: Vec<LocalDecl> = lean_types::List::<LocalDecl>::cast_ref(&caps[0])
                .iter()
                .cloned()
                .collect();
            m.with_existing_local_decls(&decls, k)
        }),
    )
}

type BinderInfos = lean_obj::LArray<
    lean_types::Prod<lean_types::lean::expr::FVarId, lean_types::Boxed<BinderInfo>>,
>;

/// `withNewBinderInfos bs k`.
#[lean_obj::lean_export("Lean.Meta.withNewBinderInfos", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_new_binder_infos(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    bs: BinderInfos,
    k: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        k,
        vec![bs.into_obj()],
        Arc::new(|m, caps, k| {
            let bs: Vec<_> = BinderInfos::cast_ref(&caps[0])
                .iter()
                .map(|p| (p.fst().clone(), p.snd().get()))
                .collect();
            crate::meta::scoped::with_new_binder_infos_imp(m, &bs, k)
        }),
    )
}

/// `withImplicitBinderInfos bs k`: `withNewBinderInfos` with each `bs[i].fvarId!` implicit.
#[lean_obj::lean_export("Lean.Meta.withImplicitBinderInfos", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_implicit_binder_infos(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    bs: lean_obj::LArray<Expr>,
    k: Obj,
) -> Obj {
    let infos: Vec<_> = bs
        .iter()
        .map(|b| {
            lean_types::Prod::new(
                crate::data::vocab::expr::fvar_id_bang(b),
                lean_types::Boxed::new(BinderInfo::Implicit),
            )
        })
        .collect();
    with_new_binder_infos(ctl, monad, lean_obj::LArray::from_vec(infos), k)
}

/// `withPrimedNames xs k`.
#[lean_obj::lean_export("Lean.Meta.withPrimedNames", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_primed_names(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    xs: lean_obj::LArray<Expr>,
    k: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        k,
        vec![xs.into_obj()],
        Arc::new(|m, caps, k| {
            crate::meta::scoped::with_primed_names_imp(
                m,
                lean_obj::LArray::<Expr>::cast_ref(&caps[0]).clone(),
                k,
            )
        }),
    )
}

/// `withResetZetaDeltaFVarIds x` (private): an empty `zetaDeltaFVarIds`, the old set put back.
fn with_reset_zeta_delta_fvar_ids(
    m: &mut MetaM<'_>,
    k: &dyn Fn(&mut MetaM<'_>) -> MetaResult<Obj>,
) -> MetaResult<Obj> {
    use lean_types::lean::meta::basic::StateApi as _;
    let saved = m.with_state(|s| s.zeta_delta_f_var_ids().clone());
    m.state()
        .update(|s| s.with_zeta_delta_f_var_ids(slean_rt::containers::TreeSetExt::empty()));
    let r = k(m);
    m.state().update(|s| s.with_zeta_delta_f_var_ids(saved));
    r
}

type FVarIdSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>;

/// `withTrackingZetaDeltaSet s x`: with an empty `s`, tracking off; otherwise a fresh cache,
/// `zetaDeltaSet := s` and tracking on; `zetaDeltaFVarIds` reset either way.
#[lean_obj::lean_export("Lean.Meta.withTrackingZetaDeltaSet", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_tracking_zeta_delta_set(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    s: FVarIdSet,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![s.into_obj()],
        Arc::new(|m, caps, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            let s = FVarIdSet::cast_ref(&caps[0]).clone();
            if slean_rt::containers::TreeSetExt::is_empty(&s) {
                with_ctx_mod(
                    m,
                    |ctx| ctx.with_track_zeta_delta(false),
                    |m| with_reset_zeta_delta_fvar_ids(m, k),
                )
            } else {
                keeping_cache(m, true, &|m| {
                    let s = s.clone();
                    with_ctx_mod(
                        m,
                        |ctx| ctx.with_zeta_delta_set(s).with_track_zeta_delta(true),
                        |m| with_reset_zeta_delta_fvar_ids(m, k),
                    )
                })
            }
        }),
    )
}

/// `withZetaDeltaSet s x`: `x` alone when `s` is empty, otherwise a fresh cache and
/// `zetaDeltaSet := s`.
#[lean_obj::lean_export("Lean.Meta.withZetaDeltaSet", erased = [0, 3], red_arg(x1, x2, x4, x5))]
pub fn with_zeta_delta_set(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    s: FVarIdSet,
    x: Obj,
) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        vec![s.into_obj()],
        Arc::new(|m, caps, k| {
            use lean_types::lean::meta::basic::ContextApi as _;
            let s = FVarIdSet::cast_ref(&caps[0]).clone();
            if slean_rt::containers::TreeSetExt::is_empty(&s) {
                k(m)
            } else {
                keeping_cache(m, true, &|m| {
                    let s = s.clone();
                    with_ctx_mod(m, |ctx| ctx.with_zeta_delta_set(s), k)
                })
            }
        }),
    )
}

/// `withoutModifyingMCtx x`: the metavariable context and the cache put back whatever happens.
#[lean_obj::lean_export("Lean.Meta.withoutModifyingMCtx", erased = [0, 3], red_arg(x1, x2, x4))]
pub fn without_modifying_mctx(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| {
            use lean_types::lean::meta::basic::StateApi as _;
            let mctx = m.mctx().clone();
            let cache = m.with_state(|s| s.cache().clone());
            let r = k(m);
            m.state().update(|s| s.with_cache(cache).with_mctx(mctx));
            r
        }),
    )
}

/// `withReplaceFVarId fvarId e x` (at `MetaM`): `fvarId` replaced by `e` in the local context
/// and dropped from the local instances.
#[lean_obj::lean_export("Lean.Meta.withReplaceFVarId", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn with_replace_fvar_id(
    m: &mut MetaM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    e: Expr,
    x: Obj,
) -> MetaResult<Obj> {
    use lean_types::lean::meta::basic::ContextApi as _;
    let lctx = crate::data::vocab::local_context::lctx_replace_fvar_id(
        fvar_id.clone(),
        e,
        m.lctx().clone(),
    );
    let insts = crate::data::vocab::metavar_context::local_instances_erase(
        m.local_instances().clone(),
        fvar_id,
    );
    with_ctx_mod(
        m,
        |ctx| ctx.with_lctx(lctx).with_local_instances(insts),
        |m| run(m, &x),
    )
}

/// `isDefEqNoConstantApprox t s`: `isDefEq t s` under `approxDefEq`.
#[lean_obj::lean_export("Lean.Meta.isDefEqNoConstantApprox", boxed)]
pub fn is_def_eq_no_constant_approx(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    use lean_types::lean::meta::basic::ConfigApi as _;
    with_config_mod(
        m,
        |c| {
            c.with_fo_approx(true)
                .with_ctx_approx(true)
                .with_quasi_pattern_approx(true)
        },
        |m| m.is_def_eq(t, s),
    )
}

/// `withErasedFVars fvarIds k`: `withLCtx` on the context without `fvarIds` (read with the
/// `MonadLCtx` dictionary) and the local instances without them (`getLocalInstances`, lifted).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withErasedFVars", erased = [0, 3], red_arg(x1, x2, x4, x5, x6, x7))]
pub fn with_erased_fvars(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    lctx_inst: lean_types::lean::local_context::MonadLCtx<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    fvar_ids: lean_obj::LArray<lean_types::lean::expr::FVarId>,
    k: Obj,
) -> Obj {
    let get_lctx = lctx_inst.into_obj();
    let cont1 = Closure::from_fn_with(
        vec![
            ctl.clone().into_obj(),
            monad.clone().into_obj(),
            lift.clone().into_obj(),
            fvar_ids.into_obj(),
            k,
        ],
        1,
        |caps, args| {
            let lctx = args.into_iter().next().expect("the local context");
            let get_insts =
                Closure::from_monadic_fn_with::<MetaFamily>(Vec::new(), 0, |m, _, _| {
                    Ok(m.local_instances().clone().into_obj())
                });
            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(&caps[2]);
            let lifted = lift_meta(lift, get_insts.into_obj());
            let cont2 = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].clone(),
                    caps[3].clone(),
                    caps[4].clone(),
                    lctx,
                ],
                1,
                |caps, args| {
                    let insts = lean_obj::LArray::<LocalInstance>::from_obj(
                        args.into_iter().next().expect("the local instances"),
                    );
                    let ids =
                        lean_obj::LArray::<lean_types::lean::expr::FVarId>::cast_ref(&caps[2]);
                    let lctx = ids
                        .iter()
                        .fold(LocalContext::cast_ref(&caps[4]).clone(), |l, id| {
                            crate::data::vocab::local_context::erase(l, id)
                        });
                    use lean_types::lean::metavar_context::LocalInstanceApi as _;
                    let kept: Vec<LocalInstance> = insts
                        .iter()
                        .filter(|li| {
                            // v4.37's `LocalInstances.eraseAll` keeps an instance whose `fvar` is
                            // not a free variable, where v4.36's `fvarId!` panics.

                            match li.fvar().view() {
                                ExprView::Fvar { fvar_id } => !ids.iter().any(|x| x == fvar_id),
                                _ => true,
                            }
                        })
                        .cloned()
                        .collect();
                    with_lctx(
                        MonadControlT::cast_ref(&caps[0]).clone(),
                        Monad::cast_ref(&caps[1]).clone(),
                        lctx,
                        lean_obj::LArray::from_vec(kept),
                        caps[3].clone(),
                    )
                },
            );
            monad_bind(Monad::cast_ref(&caps[1]), lifted, cont2)
        },
    );
    monad_bind(&monad, get_lctx, cont1)
}

type DeclInfos =
    lean_obj::LArray<lean_types::Prod<Name, lean_types::Prod<lean_types::Boxed<BinderInfo>, Obj>>>;

/// `withLocalDecls.loop acc`: the next declaration's type built by its Lean constructor from
/// the variables so far (in `n`), then `withLocalDecl`; `k acc` once all are declared.
fn with_local_decls_loop(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    infos: &DeclInfos,
    k: &Obj,
    kind: LocalDeclKind,
    acc: lean_obj::LArray<Expr>,
) -> Obj {
    let i = acc.len();
    let Some(info) = infos.get(i).cloned() else {
        return Closure::cast_ref(k).apply(vec![acc.into_obj()]);
    };
    let ty_n = Closure::cast_ref(info.snd().snd()).apply(vec![acc.clone().into_obj()]);
    let cont = Closure::from_fn_with(
        vec![
            ctl.clone().into_obj(),
            monad.clone().into_obj(),
            infos.clone().into_obj(),
            k.clone(),
            acc.into_obj(),
            info.into_obj(),
        ],
        1,
        move |caps, args| {
            let ty = Expr::from_obj(args.into_iter().next().expect("the type"));
            let info = lean_types::Prod::<Name, lean_types::Prod<lean_types::Boxed<BinderInfo>, Obj>>::cast_ref(&caps[5]);
            let kk = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].clone(),
                    caps[2].clone(),
                    caps[3].clone(),
                    caps[4].clone(),
                ],
                1,
                move |caps, args| {
                    let x = Expr::from_obj(args.into_iter().next().expect("the new variable"));
                    let acc = lean_obj::LArray::<Expr>::cast_ref(&caps[4]).clone().push(x);
                    with_local_decls_loop(
                        MonadControlT::cast_ref(&caps[0]),
                        Monad::cast_ref(&caps[1]),
                        DeclInfos::cast_ref(&caps[2]),
                        &caps[3],
                        kind,
                        acc,
                    )
                },
            );
            with_local_decl(
                MonadControlT::cast_ref(&caps[0]).clone(),
                Monad::cast_ref(&caps[1]).clone(),
                info.fst().clone(),
                info.snd().fst().get(),
                ty,
                kk.into_obj(),
                kind,
            )
        },
    );
    monad_bind(monad, ty_n, cont)
}

/// `withLocalDecls declInfos k kind`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withLocalDecls", erased = [0, 3], boxed, red_arg(x1, x2, x5, x6, x7), red_arg_boxed, repr(x7 = u8))]
pub fn with_local_decls(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    _inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    infos: DeclInfos,
    k: Obj,
    kind: LocalDeclKind,
) -> Obj {
    with_local_decls_loop(&ctl, &monad, &infos, &k, kind, lean_obj::LArray::new())
}

/// `withLocalDeclsD declInfos k kind`: `withLocalDecls` with default binders.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withLocalDeclsD", erased = [0, 3], boxed, red_arg(x1, x2, x5, x6, x7), red_arg_boxed, repr(x7 = u8))]
pub fn with_local_decls_d(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    infos: lean_obj::LArray<lean_types::Prod<Name, Obj>>,
    k: Obj,
    kind: LocalDeclKind,
) -> Obj {
    let infos: Vec<_> = infos
        .iter()
        .map(|p| {
            lean_types::Prod::new(
                p.fst().clone(),
                lean_types::Prod::new(lean_types::Boxed::new(BinderInfo::Default), p.snd().clone()),
            )
        })
        .collect();
    with_local_decls(
        ctl,
        monad,
        inhabited,
        lean_obj::LArray::from_vec(infos),
        k,
        kind,
    )
}

/// `withLocalDeclsDND declInfos k kind`: `withLocalDeclsD` with constant types (`pure`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.withLocalDeclsDND", erased = [0, 3], boxed, red_arg(x1, x2, x5, x6, x7), red_arg_boxed, repr(x7 = u8))]
pub fn with_local_decls_dnd(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    inhabited: &lean_types::init::prelude::Inhabited<Obj>,
    infos: lean_obj::LArray<lean_types::Prod<Name, Expr>>,
    k: Obj,
    kind: LocalDeclKind,
) -> Obj {
    let infos: Vec<_> = infos
        .iter()
        .map(|p| {
            let ctor = Closure::from_fn_with(
                vec![monad.clone().into_obj(), p.snd().clone().into_obj()],
                1,
                |caps, _| monad_pure(Monad::cast_ref(&caps[0]), caps[1].clone()),
            );
            lean_types::Prod::new(p.fst().clone(), ctor.into_obj())
        })
        .collect();
    with_local_decls_d(
        ctl,
        monad,
        inhabited,
        lean_obj::LArray::from_vec(infos),
        k,
        kind,
    )
}

/// `freshenUserNamesSinceIdx lctx idx` (private) in `MetaM`: each declaration from `idx` on
/// whose user name has no macro scope gets `mkFreshUserName` of it.
fn freshen_user_names_since_idx(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    idx: usize,
) -> MetaResult<LocalContext> {
    use lean_types::lean::local_context::LocalContextApi as _;
    use slean_rt::containers::PersistentArrayExt as _;
    let mut lctx = lctx;
    let n = crate::data::vocab::local_context::num_indices(lctx.clone())
        .to_small()
        .unwrap_or(usize::MAX);
    for i in idx..n {
        let Some(decl) = lctx.decls().get(i).and_then(|d| d.get().cloned()) else {
            continue;
        };
        let user_name = crate::data::vocab::local_context::user_name(&decl);
        if !slean_init::core_data::init::prelude::name_has_macro_scopes(&user_name) {
            let fresh = crate::env::core_m_ops::mk_fresh_user_name(m.core_mut(), user_name)?;
            use crate::meta::basic::LocalDeclExt as _;
            lctx = crate::data::vocab::local_context::lctx_set_user_name(
                lctx,
                decl.fvar_id().clone(),
                fresh,
            );
        }
    }
    Ok(lctx)
}

/// `mvarId.freshenLCtxUserNamesSinceIdx idx`, through the `Monad`, `MonadMCtx` and `MonadLiftT
/// MetaM` dictionaries.
#[lean_obj::lean_export("Lean.MVarId.freshenLCtxUserNamesSinceIdx", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn freshen_lctx_user_names_since_idx(
    monad: Monad<Obj>,
    mctx_inst: lean_types::lean::metavar_context::MonadMCtx<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    mvar_id: lean_types::lean::expr::MVarId,
    idx: Nat,
) -> Obj {
    let get_mctx = dict_field(mctx_inst.obj(), 0);
    let cont = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            mctx_inst.into_obj(),
            lift.into_obj(),
            mvar_id.into_obj(),
            idx.into_obj(),
        ],
        1,
        |caps, args| {
            use lean_types::lean::metavar_context::MetavarDeclApi as _;
            let mctx = MetavarContext::from_obj(args.into_iter().next().expect("the mctx"));
            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(&caps[2]);
            let mvar_id = lean_types::lean::expr::MVarId::cast_ref(&caps[3]).clone();
            let decl = crate::data::vocab::metavar_context::find_decl_q(&mctx, &mvar_id);
            let Some(decl) = decl.get().cloned() else {
                let action = Closure::from_monadic_fn_with::<MetaFamily>(
                    vec![mvar_id.into_obj()],
                    0,
                    |m, caps, _| {
                        use lean_types::lean::expr::MVarIdApi as _;
                        let id = lean_types::lean::expr::MVarId::cast_ref(&caps[0]);
                        let msg = crate::m!("unknown metavariable ", id.name().clone());
                        crate::meta::imports::throw_error_meta::<Obj>(m, msg)
                            .map_err(Value::into_obj)
                    },
                );
                return lift_meta(lift, action.into_obj());
            };
            let idx = Nat::cast_ref(&caps[4]).to_small().unwrap_or(usize::MAX);
            let freshen = Closure::from_monadic_fn_with::<MetaFamily>(
                vec![decl.lctx().clone().into_obj()],
                0,
                move |m, caps, _| {
                    freshen_user_names_since_idx(m, LocalContext::cast_ref(&caps[0]).clone(), idx)
                        .map(Value::into_obj)
                        .map_err(Value::into_obj)
                },
            );
            let lifted = lift_meta(lift, freshen.into_obj());
            let cont2 = Closure::from_fn_with(
                vec![caps[1].clone(), caps[3].clone(), decl.into_obj()],
                1,
                |caps, args| {
                    let lctx = LocalContext::from_obj(args.into_iter().next().expect("the lctx"));
                    let f = Closure::from_fn_with(
                        vec![caps[1].clone(), caps[2].clone(), lctx.into_obj()],
                        1,
                        |caps, args| {
                            use lean_types::lean::metavar_context::{
                                MetavarContextApi as _, MetavarDeclApi as _,
                            };
                            use slean_rt::containers::PersistentHashMapExt as _;
                            let mctx = MetavarContext::from_obj(
                                args.into_iter().next().expect("the mctx"),
                            );
                            let decl =
                                lean_types::lean::metavar_context::MetavarDecl::cast_ref(&caps[1])
                                    .clone()
                                    .with_lctx(LocalContext::cast_ref(&caps[2]).clone());
                            let decls = mctx.decls().clone().insert(
                                lean_types::lean::expr::MVarId::cast_ref(&caps[0]).clone(),
                                decl,
                            );
                            mctx.with_decls(decls).into_obj()
                        },
                    );
                    let modify = dict_field(&caps[0], 1);
                    Closure::from_obj(modify).apply(vec![f.into_obj()])
                },
            );
            monad_bind(Monad::cast_ref(&caps[0]), lifted, cont2)
        },
    );
    monad_bind(&monad, get_mctx, cont)
}

/// `withInstancesTypeCheckNote e x`: `x` with the lazy note appended to its error messages
/// (`Meta.mapError`). The note is empty when `e` type-checks at `.implicit` transparency;
/// otherwise it gives the type-check error.
#[lean_obj::lean_export("Lean.Meta.withInstancesTypeCheckNote", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_instances_type_check_note(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    x: Obj,
) -> Obj {
    let es = lean_obj::LArray::from_vec(vec![e.clone()]);
    let act = Closure::from_monadic_fn_with::<MetaFamily>(vec![e.into_obj()], 0, |m, caps, _| {
        let e = Expr::cast_ref(&caps[0]).clone();
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                crate::meta::check::check(
                    m,
                    &e,
                    lean_types::init::meta_types::TransparencyMode::Implicit,
                )?;
                Ok(crate::lean_globals::lean::message::NIL.get().clone())
            },
            |_, ex: Exception| {
                let msg = crate::m!(
                    "The target expression is not type-correct under the `implicit` transparency level, which may have triggered the failure. This is usually caused by unfolding of semireducible definitions in prior tactic steps. Use `set_option linter.tacticCheckInstances true` to investigate the source of the issue.\nFull error:",
                    crate::core::rt::message::indent_d(crate::env::exception::to_message_data(ex))
                );
                Ok(crate::data::vocab::message::message_note(msg))
            },
        );
        r.map(Value::into_obj).map_err(Value::into_obj)
    });
    let note = crate::meta::basic_misc::message_data_of_lazy_m(act.into_obj(), es);
    let f = Closure::from_fn_with(vec![note.into_obj()], 1, |caps, args| {
        use lean_types::lean::message::{MessageData, MessageDataApi as _};
        let m = MessageData::from_obj(args.into_iter().next().expect("the message"));
        MessageData::compose(m, MessageData::cast_ref(&caps[0]).clone()).into_obj()
    });
    map_error(ctl, monad, x, f.into_obj())
}

/// `defaultInstanceExtension.getState env` (its own async mode, no async declaration).
fn default_instances_state(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::meta::instances::DefaultInstances {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext_obj = crate::lean_globals::lean::meta::instances::DEFAULT_INSTANCE_EXTENSION.get();
    let ext =
        lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext_obj);
    let am = ext.to_env_extension().async_mode().clone();
    ::lean_obj::retype(crate::env::env_extension::simple_get_state(
        ::lean_obj::retype(
            crate::lean_globals::lean::meta::instances::INST_INHABITED_DEFAULT_INSTANCES
                .get()
                .clone(),
        ),
        ext_obj,
        env.clone(),
        &am,
        Name::anonymous(),
    ))
}

/// `getDefaultInstancesPriorities`: `return (defaultInstanceExtension.getState (← getEnv))
/// .priorities` through the `Monad` and `MonadEnv` dictionaries.
#[lean_obj::lean_export("Lean.Meta.getDefaultInstancesPriorities", erased = [0], red_arg(x1, x2))]
pub fn get_default_instances_priorities(
    monad: Monad<Obj>,
    env_inst: lean_types::lean::environment::MonadEnv<Obj>,
) -> Obj {
    let get_env = dict_field(env_inst.obj(), 0);
    let cont = Closure::from_fn_with(vec![monad.clone().into_obj()], 1, |caps, args| {
        use lean_types::lean::meta::instances::DefaultInstancesApi as _;
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            args.into_iter().next().expect("the environment"),
        );
        let p = default_instances_state(&env).priorities().clone();
        monad_pure(Monad::cast_ref(&caps[0]), p.into_obj())
    });
    monad_bind(&monad, get_env, cont)
}

/// `getDefaultInstances className`: the class's default instances (none when absent); while
/// exporting, only those whose instance is in the environment.
#[lean_obj::lean_export("Lean.Meta.getDefaultInstances", erased = [0], red_arg(x1, x2, x3))]
pub fn get_default_instances(
    monad: Monad<Obj>,
    env_inst: lean_types::lean::environment::MonadEnv<Obj>,
    class_name: Name,
) -> Obj {
    let get_env = dict_field(env_inst.obj(), 0);
    let cont = Closure::from_fn_with(
        vec![monad.clone().into_obj(), class_name.into_obj()],
        1,
        |caps, args| {
            use lean_types::lean::environment::LeanEnvironmentApi as _;
            use lean_types::lean::meta::instances::DefaultInstancesApi as _;
            use slean_rt::containers::TreeMapExt as _;
            type Insts = lean_types::List<lean_types::Prod<Name, Nat>>;
            let env = lean_types::lean::environment::LeanEnvironment::from_obj(
                args.into_iter().next().expect("the environment"),
            );
            let map: lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Insts> =
                Value::from_obj(default_instances_state(&env).default_instances().clone());
            let insts = map
                .get(
                    slean_rt::containers::name::quick_cmp,
                    Name::cast_ref(&caps[1]),
                )
                .cloned()
                .unwrap_or_else(lean_types::List::nil);
            let insts = if env.is_exporting() {
                let kept: Vec<_> = insts
                    .iter()
                    .filter(|p| {
                        crate::env::environment::contains(env.clone(), p.fst().clone(), true)
                    })
                    .cloned()
                    .collect();
                lean_types::List::from_vec(kept)
            } else {
                insts
            };
            monad_pure(Monad::cast_ref(&caps[0]), insts.into_obj())
        },
    );
    monad_bind(&monad, get_env, cont)
}

// v4.37 keeps the instance names in a `DeclKeyedMap`: `Instances.erase` is held there.

/// `Instances.erase d declName`: Lean's error unless `declName` is an instance, then
/// `d.eraseCore declName`.
#[lean_obj::lean_export("Lean.Meta.Instances.erase", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn instances_erase(
    monad: Monad<Obj>,
    err: lean_types::lean::exception::MonadError<Obj>,
    d: lean_types::lean::meta::instances::Instances,
    decl_name: Name,
) -> Obj {
    use slean_rt::containers::PersistentHashMapExt as _;
    let erased = crate::meta::instances::instances_erase_core(d.clone(), decl_name.clone());
    let check = if crate::env::decl_keyed_map::contains(
        crate::meta::instances::instance_names(&d),
        &decl_name,
    ) {
        monad_pure(&monad, Obj::boxed(0))
    } else {
        let msg = crate::m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` does not have [instance] attribute"
        );
        crate::env::exception::throw_error(monad.clone(), err, msg)
    };
    let cont = Closure::from_fn_with(
        vec![monad.clone().into_obj(), erased.into_obj()],
        1,
        |caps, _| monad_pure(Monad::cast_ref(&caps[0]), caps[1].clone()),
    );
    monad_bind(&monad, check, cont)
}

/// `Meta.forEachSorryM e fn`: Lean's `forEachExpr'` (ForEachExpr is not swapped) visiting `e`,
/// with `fn` on each sorry (`getSorry?`) and no descent below it.
#[lean_obj::lean_export("Lean.Meta.forEachSorryM", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn for_each_sorry_m(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    e: Expr,
    f: Obj,
) -> Obj {
    let visit = Closure::from_fn_with(vec![monad.clone().into_obj(), f], 1, |caps, args| {
        let e = Expr::from_obj(args.into_iter().next().expect("the subterm"));
        let monad = Monad::cast_ref(&caps[0]);
        match crate::meta::sorry::get_sorry_q(&e) {
            Some(s) => {
                let fs = Closure::cast_ref(&caps[1]).apply1(s.into_obj());
                let cont = Closure::from_fn_with(vec![caps[0].clone()], 1, |caps, _| {
                    monad_pure(Monad::cast_ref(&caps[0]), Obj::boxed(0))
                });
                monad_bind(monad, fs, cont)
            }
            None => monad_pure(monad, Obj::boxed(1)),
        }
    });
    for_each_expr_prime(monad, lift, ctl, e, visit.into_obj())
}

/// `decl.forEachSorryM fn`: `decl.forExprM (Meta.forEachSorryM · fn)`.
#[lean_obj::lean_export("Lean.Declaration.forEachSorryM", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn declaration_for_each_sorry_m(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    decl: lean_types::lean::declaration::Declaration,
    f: Obj,
) -> Obj {
    let g = Closure::from_fn_with(
        vec![monad.clone().into_obj(), lift.into_obj(), ctl.into_obj(), f],
        1,
        |caps, args| {
            let e = Expr::from_obj(args.into_iter().next().expect("the expression"));
            for_each_sorry_m(
                Monad::cast_ref(&caps[0]).clone(),
                lean_types::init::prelude::MonadLiftT::cast_ref(&caps[1]).clone(),
                MonadControlT::cast_ref(&caps[2]).clone(),
                e,
                caps[3].clone(),
            )
        },
    );
    declaration_for_expr_m(&monad, &decl, &g.into_obj())
}

/// `decl.forExprM f` (Declaration.lean:226, `decl.foldExprM (fun _ a => f a) ()`): `f` on each
/// type and value in `foldExprM`'s order, chained with `bind`. An axiom is `f type` alone. A
/// definition, theorem or opaque is `f type` then `f value`. `quotDecl`, `mutualDefnDecl` and
/// `inductDecl` fold with `foldlM`, so they end in `pure ()`.
pub fn declaration_for_expr_m(
    monad: &Monad<Obj>,
    decl: &lean_types::lean::declaration::Declaration,
    f: &Obj,
) -> Obj {
    use lean_types::lean::declaration::{
        AxiomValApi as _, ConstantValApi as _, ConstructorApi as _, DeclarationView,
        DefinitionValApi as _, InductiveTypeApi as _, OpaqueValApi as _, TheoremValApi as _,
    };
    let (exprs, trailing_pure): (Vec<Expr>, bool) = match decl.view() {
        DeclarationView::QuotDecl => (Vec::new(), true),
        DeclarationView::AxiomDecl { val } => (vec![val.to_constant_val().r#type().clone()], false),
        DeclarationView::DefnDecl { val } => (
            vec![val.to_constant_val().r#type().clone(), val.value().clone()],
            false,
        ),
        DeclarationView::ThmDecl { val } => (
            vec![val.to_constant_val().r#type().clone(), val.value().clone()],
            false,
        ),
        DeclarationView::OpaqueDecl { val } => (
            vec![val.to_constant_val().r#type().clone(), val.value().clone()],
            false,
        ),
        DeclarationView::MutualDefnDecl { defns } => (
            defns
                .iter()
                .flat_map(|v| [v.to_constant_val().r#type().clone(), v.value().clone()])
                .collect(),
            true,
        ),
        DeclarationView::InductDecl { types, .. } => (
            types
                .iter()
                .flat_map(|t| {
                    std::iter::once(t.r#type().clone())
                        .chain(t.ctors().iter().map(|c| c.r#type().clone()))
                        .collect::<Vec<_>>()
                })
                .collect(),
            true,
        ),
    };
    let f = Closure::cast_ref(f);
    let mut acc: Option<Obj> = trailing_pure.then(|| monad_pure(monad, Obj::boxed(0)));
    for e in exprs.into_iter().rev() {
        let act = f.apply1(e.into_obj());
        acc = Some(match acc {
            None => act,
            Some(rest) => monad_bind(
                monad,
                act,
                Closure::from_fn_with(vec![rest], 1, |caps, _| caps[0].clone()),
            ),
        });
    }
    acc.unwrap_or_else(|| monad_pure(monad, Obj::boxed(0)))
}

/// `forEachExpr e f` (Meta/ForEachExpr.lean:76): `forEachExpr' e fun e => do f e; return true`,
/// generic over the monad's dictionaries.
#[lean_obj::lean_export("Lean.Meta.forEachExpr", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn for_each_expr(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    e: Expr,
    f: Obj,
) -> Obj {
    let visit = Closure::from_fn_with(vec![monad.clone().into_obj(), f], 1, |caps, args| {
        let e = args.into_iter().next().expect("the subterm");
        let monad = Monad::cast_ref(&caps[0]);
        let fe = Closure::cast_ref(&caps[1]).apply1(e);
        let cont = Closure::from_fn_with(vec![caps[0].clone()], 1, |caps, _| {
            monad_pure(Monad::cast_ref(&caps[0]), Obj::boxed(1))
        });
        monad_bind(monad, fe, cont)
    });
    for_each_expr_prime(monad, lift, ctl, e, visit.into_obj())
}

/// A Lean `MetaM` action running the Rust `act` on its captures.
pub(crate) fn meta_action(
    caps: Vec<Obj>,
    act: fn(&mut MetaM<'_>, &[Obj]) -> MetaResult<Obj>,
) -> Obj {
    Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, move |m, caps, _| {
        act(m, caps).map_err(Value::into_obj)
    })
    .into_obj()
}

/// `abstractProof proof cache postprocessType`, through the caller's dictionaries:
/// `withoutExporting (inferType proof)`, then `Core.betaReduce` and `zetaReduce` (lifted), then
/// `postprocessType`, then `mkAuxTheorem (cache := cache && !proof.hasSorry) type proof
/// (zetaDelta := true)` (lifted).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.abstractProof", erased = [0], boxed, red_arg(x1, x2, x3, x5, x6, x7, x8), red_arg_boxed)]
pub fn abstract_proof(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    env_inst: lean_types::lean::environment::MonadEnv<Obj>,
    opts_inst: &lean_types::lean::data::options::MonadOptions<Obj>,
    fin: lean_types::init::control::except::MonadFinally<Obj>,
    proof: Expr,
    cache: bool,
    postprocess: Obj,
) -> Obj {
    let infer = meta_action(vec![proof.clone().into_obj()], |m, caps| {
        m.infer_type(Expr::cast_ref(&caps[0]).clone())
            .map(Value::into_obj)
    });
    let step1 = crate::env::environment::without_exporting(
        monad.clone(),
        env_inst,
        fin,
        opts_inst,
        lift_meta(&lift, infer),
        true,
    );
    let cache = cache && !crate::meta::abstract_nested_proofs::has_sorry(&proof);
    let cont1 = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            lift.into_obj(),
            postprocess,
            proof.into_obj(),
            Obj::boxed(cache as usize),
        ],
        1,
        |caps, args| {
            let ty = args.into_iter().next().expect("the type");
            let monad = Monad::cast_ref(&caps[0]);
            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(&caps[1]);
            let reduce = meta_action(vec![ty], |m, caps| {
                let ty =
                    crate::meta::transform::beta_reduce(m.core_mut(), Expr::cast_ref(&caps[0]))?;
                crate::meta::transform::zeta_reduce(m, &ty, true, true, true).map(Value::into_obj)
            });
            let post = caps[2].clone();
            let cont2 = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].clone(),
                    post,
                    caps[3].clone(),
                    caps[4].clone(),
                ],
                1,
                |caps, args| {
                    let ty = args.into_iter().next().expect("the reduced type");
                    let monad = Monad::cast_ref(&caps[0]);
                    let pty = Closure::cast_ref(&caps[2]).apply1(ty);
                    let cont3 = Closure::from_fn_with(
                        vec![caps[1].clone(), caps[3].clone(), caps[4].clone()],
                        1,
                        |caps, args| {
                            let ty = args.into_iter().next().expect("the final type");
                            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(
                                &caps[0],
                            );
                            let mk = meta_action(
                                vec![ty, caps[1].clone(), caps[2].clone()],
                                |m, caps| {
                                    crate::meta::closure::mk_aux_theorem(
                                        m,
                                        Expr::cast_ref(&caps[0]),
                                        Expr::cast_ref(&caps[1]),
                                        true,
                                        lean_types::Option::none(),
                                        caps[2].unbox() == Some(1),
                                    )
                                    .map(Value::into_obj)
                                },
                            );
                            lift_meta(lift, mk)
                        },
                    );
                    monad_bind(monad, pty, cont3)
                },
            );
            monad_bind(monad, lift_meta(lift, reduce), cont2)
        },
    );
    monad_bind(&monad, step1, cont1)
}

/// `instantiateStructDefaultValueFn?.go? usedFields e`: each leading lambda's field value from
/// the Lean `fieldVal?` (in `n`), kept only when its type is defeq to the binder's (lifted);
/// the body, without an outer `id _ a`, with the fields used.
fn struct_default_go(
    monad: &Monad<Obj>,
    lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    field_val: &Obj,
    used: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    e: Expr,
) -> Obj {
    let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        ..
    } = e.view()
    else {
        // `let_expr id _ a := e` (match_expr: `e.cleanupAnnotations`, then `id` with 2 args).
        let r = match crate::meta::expr_match::safe::app_args(&e, N_ID.get(), 2) {
            Some(args) => args[1].clone(),
            None => e.clone(),
        };
        let some = lean_types::Option::some(lean_types::Prod::new(used, r));
        return monad_pure(monad, some.into_obj());
    };
    let fv = Closure::cast_ref(field_val).apply1(binder_name.clone().into_obj());
    let cont = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            lift.clone().into_obj(),
            field_val.clone(),
            used.into_obj(),
            binder_name.clone().into_obj(),
            binder_type.clone().into_obj(),
            body.clone().into_obj(),
        ],
        1,
        |caps, args| {
            let monad = Monad::cast_ref(&caps[0]);
            let ov =
                lean_types::Option::<Expr>::from_obj(args.into_iter().next().expect("the value"));
            let Some(v) = ov.get().cloned() else {
                return monad_pure(monad, lean_types::Option::<Obj>::none().into_obj());
            };
            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(&caps[1]);
            let check = meta_action(vec![v.clone().into_obj(), caps[5].clone()], |m, caps| {
                let t = m.infer_type(Expr::cast_ref(&caps[0]).clone())?;
                let ok = m.is_def_eq(t, Expr::cast_ref(&caps[1]).clone())?;
                Ok(Obj::boxed(ok as usize))
            });
            let cont2 = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].clone(),
                    caps[2].clone(),
                    caps[3].clone(),
                    caps[4].clone(),
                    caps[6].clone(),
                    v.into_obj(),
                ],
                1,
                |caps, args| {
                    use slean_rt::containers::TreeSetExt as _;
                    let monad = Monad::cast_ref(&caps[0]);
                    if args.into_iter().next().and_then(|b| b.unbox()) != Some(1) {
                        return monad_pure(monad, lean_types::Option::<Obj>::none().into_obj());
                    }
                    let used =
                        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::cast_ref(
                            &caps[3],
                        )
                        .clone()
                        .insert(
                            slean_rt::containers::name::quick_cmp,
                            Name::cast_ref(&caps[4]).clone(),
                        );
                    let b = slean_leanobj::instantiate::instantiate1(
                        Expr::cast_ref(&caps[5]),
                        Expr::cast_ref(&caps[6]),
                    );
                    struct_default_go(
                        monad,
                        lean_types::init::prelude::MonadLiftT::cast_ref(&caps[1]),
                        &caps[2],
                        used,
                        b,
                    )
                },
            );
            monad_bind(monad, lift_meta(lift, check), cont2)
        },
    );
    monad_bind(monad, fv, cont)
}

crate::static_name! {
    N_ID = "id";
}

/// `instantiateStructDefaultValueFn? defaultFn levels? params fieldVal?`, through the caller's
/// dictionaries: Lean's getConstInfo, the levels (fresh universe metavariables unless given),
/// the value instantiated and applied to `params` (each checked by defeq when the levels were
/// not given; `none` at a non-lambda), then `go?` over the field lambdas.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.instantiateStructDefaultValueFn?", erased = [0], boxed, red_arg(x1, x2, x3, x4, x6, x7, x8, x9))]
pub fn instantiate_struct_default_value_fn_q(
    monad: Monad<Obj>,
    env_inst: lean_types::lean::environment::MonadEnv<Obj>,
    err: lean_types::lean::exception::MonadError<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    _ctl: &MonadControlT<Obj, Obj>,
    default_fn: Name,
    levels: lean_types::Option<lean_types::List<Level>>,
    params: lean_obj::LArray<Expr>,
    field_val: Obj,
) -> Obj {
    let get_info = crate::env::monad_env::get_const_info(monad.clone(), env_inst, err, default_fn);
    let cont = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            lift.into_obj(),
            levels.into_obj(),
            params.into_obj(),
            field_val,
        ],
        1,
        |caps, args| {
            let monad = Monad::cast_ref(&caps[0]);
            let lift = lean_types::init::prelude::MonadLiftT::<Obj, Obj>::cast_ref(&caps[1]);
            let cinfo = args.into_iter().next().expect("the constant");
            // `levels?.getDM (mkFreshLevelMVarsFor cinfo)` and the value: one lifted action.
            let prep = meta_action(vec![cinfo, caps[2].clone(), caps[3].clone()], |m, caps| {
                let cinfo = lean_types::lean::declaration::ConstantInfo::cast_ref(&caps[0]);
                let levels = lean_types::Option::<lean_types::List<Level>>::cast_ref(&caps[1]);
                let given = levels.get().is_some();
                let us = match levels.get() {
                    Some(us) => us.clone(),
                    None => crate::meta::meta_basic::mk_fresh_level_mvars_for(m, cinfo),
                };
                let n_params = crate::data::vocab::declaration::level_params(cinfo)
                    .iter()
                    .count();
                if us.iter().count() != n_params {
                    let _: Nat = lean_types::externs::init::prelude::panic_core(
                        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
                        lean_obj::LString::new(
                            "PANIC at Lean.Meta.instantiateStructDefaultValueFn? Lean.Meta.Structure:202:2: assertion violation: us.length == cinfo.levelParams.length\n  ",
                        ),
                    );
                }
                let mut val = crate::env::core_m_ops::instantiate_value_level_params(
                    m.core_mut(),
                    cinfo,
                    us,
                    false,
                )?;
                for param in lean_obj::LArray::<Expr>::cast_ref(&caps[2]).iter() {
                    let ExprView::Lam {
                        binder_type, body, ..
                    } = val.view()
                    else {
                        return Ok(lean_types::Option::<Expr>::none().into_obj());
                    };
                    let (t, b) = (binder_type.clone(), body.clone());
                    if !given {
                        let pt = m.infer_type(param.clone())?;
                        if !m.is_def_eq(pt, t)? {
                            return Ok(lean_types::Option::<Expr>::none().into_obj());
                        }
                    }
                    val = slean_leanobj::instantiate::instantiate1(&b, param);
                }
                Ok(lean_types::Option::some(val).into_obj())
            });
            let cont2 = Closure::from_fn_with(
                vec![caps[0].clone(), caps[1].clone(), caps[4].clone()],
                1,
                |caps, args| {
                    let monad = Monad::cast_ref(&caps[0]);
                    let ov = lean_types::Option::<Expr>::from_obj(
                        args.into_iter().next().expect("the value"),
                    );
                    let Some(val) = ov.get().cloned() else {
                        return monad_pure(monad, lean_types::Option::<Obj>::none().into_obj());
                    };
                    struct_default_go(
                        monad,
                        lean_types::init::prelude::MonadLiftT::cast_ref(&caps[1]),
                        &caps[2],
                        slean_rt::containers::TreeSetExt::empty(),
                        val,
                    )
                },
            );
            monad_bind(monad, lift_meta(lift, prep), cont2)
        },
    );
    monad_bind(&monad, get_info, cont)
}

type DTrie = lean_types::lean::meta::discr_tree::types::Trie<Obj>;
type DKey = lean_types::lean::meta::discr_tree::types::Key;
type DChild = lean_types::Prod<DKey, DTrie>;

/// `Trie.foldM initialKeys f init t` (Lean.Meta.DiscrTree.Util), through the caller's `Monad`: a
/// chain's child under its key, or a node's values in order (`Array.foldlM`, `f s keys v`) and
/// then its children's, each under its key.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.foldM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn trie_fold_m(
    monad: Monad<Obj>,
    keys: lean_obj::LArray<DKey>,
    f: Obj,
    init: Obj,
    t: DTrie,
) -> Obj {
    fold_m_trie(&monad, &f, keys, init, t)
}

fn fold_m_trie(
    monad: &Monad<Obj>,
    f: &Obj,
    keys: lean_obj::LArray<DKey>,
    init: Obj,
    t: DTrie,
) -> Obj {
    use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
    match discr_trie_view(&discr_trie_force(&t)) {
        TrieView::Chain { key, child } => {
            fold_m_trie(monad, f, keys.push(key.clone()), init, child.clone())
        }
        TrieView::Node { vs, children } => {
            let after = Closure::from_fn_with(
                vec![
                    monad.clone().into_obj(),
                    f.clone(),
                    keys.clone().into_obj(),
                    children.clone().into_obj(),
                ],
                1,
                |caps, args| {
                    let s = args.into_iter().next().expect("the accumulator");
                    let keys = lean_obj::LArray::<DKey>::cast_ref(&caps[2]).clone();
                    let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[3]).clone();
                    fold_m_children(Monad::cast_ref(&caps[0]), &caps[1], keys, cs, 0, s)
                },
            );
            let vals = fold_m_vals(monad, f, keys, vs.clone(), 0, init);
            monad_bind(monad, vals, after)
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `vs.foldlM (init := s) fun s v => f s keys v` from index `i`.
fn fold_m_vals(
    monad: &Monad<Obj>,
    f: &Obj,
    keys: lean_obj::LArray<DKey>,
    vs: lean_obj::LArray<Obj>,
    i: usize,
    s: Obj,
) -> Obj {
    let Some(a) = vs.get(i).cloned() else {
        return monad_pure(monad, s);
    };
    let step = Closure::cast_ref(f).apply(vec![s, keys.clone().into_obj(), a]);
    let k = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            f.clone(),
            keys.into_obj(),
            vs.into_obj(),
            Obj::boxed(i + 1),
        ],
        1,
        |caps, args| {
            let s = args.into_iter().next().expect("the accumulator");
            let keys = lean_obj::LArray::<DKey>::cast_ref(&caps[2]).clone();
            let vs = lean_obj::LArray::<Obj>::cast_ref(&caps[3]).clone();
            let i = caps[4].unbox().unwrap_or(usize::MAX);
            fold_m_vals(Monad::cast_ref(&caps[0]), &caps[1], keys, vs, i, s)
        },
    );
    monad_bind(monad, step, k)
}

/// `children.foldlM (init := s) fun s (k, t) => t.foldM (keys.push k) f s` from index `j`.
fn fold_m_children(
    monad: &Monad<Obj>,
    f: &Obj,
    keys: lean_obj::LArray<DKey>,
    cs: lean_obj::LArray<DChild>,
    j: usize,
    s: Obj,
) -> Obj {
    use lean_types::ProdApi as _;
    let Some((k, c)) = cs.get(j).map(|p| (p.fst().clone(), p.snd().clone())) else {
        return monad_pure(monad, s);
    };
    let step = fold_m_trie(monad, f, keys.clone().push(k), s, c);
    let next = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            f.clone(),
            keys.into_obj(),
            cs.into_obj(),
            Obj::boxed(j + 1),
        ],
        1,
        |caps, args| {
            let s = args.into_iter().next().expect("the accumulator");
            let keys = lean_obj::LArray::<DKey>::cast_ref(&caps[2]).clone();
            let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[3]).clone();
            let j = caps[4].unbox().unwrap_or(usize::MAX);
            fold_m_children(Monad::cast_ref(&caps[0]), &caps[1], keys, cs, j, s)
        },
    );
    monad_bind(monad, step, next)
}

/// `Trie.foldValuesM f init t` (Lean.Meta.DiscrTree.Util), through the caller's `Monad`: a
/// chain's child, or a node's values in order (`Array.foldlM`) and then its children's.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.foldValuesM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn trie_fold_values_m(monad: Monad<Obj>, f: Obj, init: Obj, t: DTrie) -> Obj {
    fold_values_trie(&monad, &f, init, t)
}

fn fold_values_trie(monad: &Monad<Obj>, f: &Obj, init: Obj, t: DTrie) -> Obj {
    use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
    match discr_trie_view(&discr_trie_force(&t)) {
        TrieView::Chain { child, .. } => fold_values_trie(monad, f, init, child.clone()),
        TrieView::Node { vs, children } => {
            let after = Closure::from_fn_with(
                vec![
                    monad.clone().into_obj(),
                    f.clone(),
                    children.clone().into_obj(),
                ],
                1,
                |caps, args| {
                    let s = args.into_iter().next().expect("the accumulator");
                    let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[2]).clone();
                    fold_values_children(Monad::cast_ref(&caps[0]), &caps[1], cs, 0, s)
                },
            );
            let vals = fold_values_vals(monad, f, vs.clone(), 0, init);
            monad_bind(monad, vals, after)
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `vs.foldlM (init := s) f` from index `i` (`Array.foldlM`'s loop: bind each step, `pure` at
/// the end).
fn fold_values_vals(
    monad: &Monad<Obj>,
    f: &Obj,
    vs: lean_obj::LArray<Obj>,
    i: usize,
    s: Obj,
) -> Obj {
    let Some(a) = vs.get(i).cloned() else {
        return monad_pure(monad, s);
    };
    let step = Closure::cast_ref(f).apply(vec![s, a]);
    let k = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            f.clone(),
            vs.into_obj(),
            Obj::boxed(i + 1),
        ],
        1,
        |caps, args| {
            let s = args.into_iter().next().expect("the accumulator");
            let vs = lean_obj::LArray::<Obj>::cast_ref(&caps[2]).clone();
            let i = caps[3].unbox().unwrap_or(usize::MAX);
            fold_values_vals(Monad::cast_ref(&caps[0]), &caps[1], vs, i, s)
        },
    );
    monad_bind(monad, step, k)
}

/// `children.foldlM (init := s) fun s (_, c) => c.foldValuesM (init := s) f` from index `j`.
fn fold_values_children(
    monad: &Monad<Obj>,
    f: &Obj,
    cs: lean_obj::LArray<DChild>,
    j: usize,
    s: Obj,
) -> Obj {
    use lean_types::ProdApi as _;
    let Some(c) = cs.get(j).map(|p| p.snd().clone()) else {
        return monad_pure(monad, s);
    };
    let step = fold_values_trie(monad, f, s, c);
    let k = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            f.clone(),
            cs.into_obj(),
            Obj::boxed(j + 1),
        ],
        1,
        |caps, args| {
            let s = args.into_iter().next().expect("the accumulator");
            let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[2]).clone();
            let j = caps[3].unbox().unwrap_or(usize::MAX);
            fold_values_children(Monad::cast_ref(&caps[0]), &caps[1], cs, j, s)
        },
    );
    monad_bind(monad, step, k)
}

/// `Trie.mkNode vs cs`: a chain when there are no values and one child.
fn trie_mk_node(vs: lean_obj::LArray<Obj>, cs: lean_obj::LArray<DChild>) -> DTrie {
    use lean_types::ProdApi as _;
    if vs.is_empty() && cs.len() == 1 {
        let c = cs.get(0).cloned().unwrap_or_else(|| unreachable!());
        lean_types::compat::discr_trie_chain(c.fst().clone(), c.snd().clone())
    } else {
        lean_types::compat::discr_trie_node(vs, cs)
    }
}

/// `Trie.isEmptyNode`.
fn trie_is_empty_node(t: &DTrie) -> bool {
    use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
    match discr_trie_view(&discr_trie_force(t)) {
        TrieView::Chain { .. } => false,
        TrieView::Node { vs, children } => vs.is_empty() && children.is_empty(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `Trie.mapArraysM t f` (Lean.Meta.DiscrTree.Util), through the caller's `Monad`: a chain's
/// values are `f #[]` and its child is mapped (dropped when it becomes an empty node); a node's
/// values are `f vs` and its children are mapped in order (`filterMapM`), empty ones dropped.
#[lean_obj::lean_export("Lean.Meta.DiscrTree.Trie.mapArraysM", erased = [0, 2, 3], red_arg(x1, x4, x5))]
pub fn trie_map_arrays_m(monad: Monad<Obj>, t: DTrie, f: Obj) -> Obj {
    map_arrays_trie(&monad, &f, t)
}

fn map_arrays_trie(monad: &Monad<Obj>, f: &Obj, t: DTrie) -> Obj {
    use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
    match discr_trie_view(&discr_trie_force(&t)) {
        TrieView::Chain { key, child } => {
            let vs = Closure::cast_ref(f).apply1(lean_obj::LArray::<Obj>::new().into_obj());
            let k = Closure::from_fn_with(
                vec![
                    monad.clone().into_obj(),
                    f.clone(),
                    key.clone().into_obj(),
                    child.clone().into_obj(),
                ],
                1,
                |caps, args| {
                    let vs = args.into_iter().next().expect("the values");
                    let monad = Monad::cast_ref(&caps[0]);
                    let c = map_arrays_trie(monad, &caps[1], DTrie::cast_ref(&caps[3]).clone());
                    let k2 = Closure::from_fn_with(
                        vec![caps[0].clone(), caps[2].clone(), vs],
                        1,
                        |caps, args| {
                            let c = DTrie::from_obj(args.into_iter().next().expect("the child"));
                            let cs = if trie_is_empty_node(&c) {
                                lean_obj::LArray::new()
                            } else {
                                lean_obj::LArray::from_vec(vec![DChild::new(
                                    DKey::cast_ref(&caps[1]).clone(),
                                    c,
                                )])
                            };
                            let vs = lean_obj::LArray::<Obj>::cast_ref(&caps[2]).clone();
                            monad_pure(Monad::cast_ref(&caps[0]), trie_mk_node(vs, cs).into_obj())
                        },
                    );
                    monad_bind(monad, c, k2)
                },
            );
            monad_bind(monad, vs, k)
        }
        TrieView::Node { vs, children } => {
            let vs = Closure::cast_ref(f).apply1(vs.clone().into_obj());
            let k = Closure::from_fn_with(
                vec![
                    monad.clone().into_obj(),
                    f.clone(),
                    children.clone().into_obj(),
                ],
                1,
                |caps, args| {
                    let vs = args.into_iter().next().expect("the values");
                    let monad = Monad::cast_ref(&caps[0]);
                    let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[2]).clone();
                    let mapped =
                        map_arrays_children(monad, &caps[1], cs, 0, lean_obj::LArray::new());
                    let k2 = Closure::from_fn_with(vec![caps[0].clone(), vs], 1, |caps, args| {
                        let cs = lean_obj::LArray::<DChild>::from_obj(
                            args.into_iter().next().expect("the children"),
                        );
                        let vs = lean_obj::LArray::<Obj>::cast_ref(&caps[1]).clone();
                        monad_pure(Monad::cast_ref(&caps[0]), trie_mk_node(vs, cs).into_obj())
                    });
                    monad_bind(monad, mapped, k2)
                },
            );
            monad_bind(monad, vs, k)
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `children.filterMapM fun (k, child) => …` from index `j`, the kept children in `acc`.
fn map_arrays_children(
    monad: &Monad<Obj>,
    f: &Obj,
    cs: lean_obj::LArray<DChild>,
    j: usize,
    acc: lean_obj::LArray<DChild>,
) -> Obj {
    use lean_types::ProdApi as _;
    let Some(p) = cs.get(j).cloned() else {
        return monad_pure(monad, acc.into_obj());
    };
    let step = map_arrays_trie(monad, f, p.snd().clone());
    let k = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            f.clone(),
            cs.into_obj(),
            Obj::boxed(j + 1),
            acc.into_obj(),
            p.fst().clone().into_obj(),
        ],
        1,
        |caps, args| {
            let c = DTrie::from_obj(args.into_iter().next().expect("the child"));
            let mut acc = lean_obj::LArray::<DChild>::cast_ref(&caps[4]).clone();
            if !trie_is_empty_node(&c) {
                acc = acc.push(DChild::new(DKey::cast_ref(&caps[5]).clone(), c));
            }
            let cs = lean_obj::LArray::<DChild>::cast_ref(&caps[2]).clone();
            let j = caps[3].unbox().unwrap_or(usize::MAX);
            map_arrays_children(Monad::cast_ref(&caps[0]), &caps[1], cs, j, acc)
        },
    );
    monad_bind(monad, step, k)
}

/// forEachExpr' context shared by its closures: the caller's `Monad`, `MonadLiftT MetaM` and
/// `MonadControlT MetaM` dictionaries, `fn`, and the cache reference (`MonadCacheT Expr Unit`).
type FeCtx = lean_obj::LArray<Obj>;

fn fe_monad(ctx: &FeCtx) -> &Monad<Obj> {
    Monad::cast_ref(ctx.get(0).unwrap_or_else(|| unreachable!()))
}
fn fe_lift(ctx: &FeCtx) -> &lean_types::init::prelude::MonadLiftT<Obj, Obj> {
    lean_types::init::prelude::MonadLiftT::cast_ref(ctx.get(1).unwrap_or_else(|| unreachable!()))
}
fn fe_ctl(ctx: &FeCtx) -> &MonadControlT<Obj, Obj> {
    MonadControlT::cast_ref(ctx.get(2).unwrap_or_else(|| unreachable!()))
}
fn fe_fn(ctx: &FeCtx) -> &Obj {
    ctx.get(3).unwrap_or_else(|| unreachable!())
}
fn fe_cache(ctx: &FeCtx) -> &Obj {
    ctx.get(4).unwrap_or_else(|| unreachable!())
}

type FeCache = lean_types::lean_std::data::hash_set::basic::HashSet<Expr>;
type FeRef = lean_types::init::system::st::Ref<Obj, FeCache>;

/// `forEachExpr' input fn` (Lean.Meta.ForEachExpr), through the caller's dictionaries: a fresh
/// expression cache, then `visit input`.
#[lean_obj::lean_export("Lean.Meta.forEachExpr'", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn for_each_expr_prime(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    input: Expr,
    f: Obj,
) -> Obj {
    // `MonadCacheT.run`: the cache is created when the action runs.
    let mk = meta_action(vec![], |_, _| {
        use slean_rt::containers::HashSetExt as _;
        Ok(slean_init::system::init::system::io::mk_ref(
            ::lean_obj::retype(FeCache::empty()),
        ))
    });
    let k = Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            lift.clone().into_obj(),
            ctl.into_obj(),
            f,
            input.into_obj(),
        ],
        1,
        |caps, args| {
            let r = args.into_iter().next().expect("the cache");
            let ctx = lean_obj::LArray::from_vec(vec![
                caps[0].clone(),
                caps[1].clone(),
                caps[2].clone(),
                caps[3].clone(),
                r,
            ]);
            fe_visit(&ctx, Expr::cast_ref(&caps[4]).clone())
        },
    );
    monad_bind(&monad, lift_meta(&lift, mk), k)
}

/// `forEachExpr'.visit e`: `checkCache e` around `fn e` and, when it says so, the children
/// (binders through visitForall/visitLambda/visitLet, which create the free variables).
fn fe_visit(ctx: &FeCtx, e: Expr) -> Obj {
    let check = meta_action(
        vec![fe_cache(ctx).clone(), e.clone().into_obj()],
        |_, caps| {
            use slean_rt::containers::HashSetExt as _;
            let set: FeCache =
                lean_types::externs::init::system::st::r_ref_get_(FeRef::cast_ref(&caps[0]));
            Ok(Obj::boxed(set.contains(Expr::cast_ref(&caps[1])) as usize))
        },
    );
    let k = Closure::from_fn_with(
        vec![ctx.clone().into_obj(), e.into_obj()],
        1,
        |caps, args| {
            let ctx = FeCtx::cast_ref(&caps[0]);
            let monad = fe_monad(ctx);
            if args.into_iter().next().and_then(|b| b.unbox()) == Some(1) {
                return monad_pure(monad, Obj::boxed(0));
            }
            let run = Closure::cast_ref(fe_fn(ctx)).apply1(caps[1].clone());
            let k2 =
                Closure::from_fn_with(vec![caps[0].clone(), caps[1].clone()], 1, |caps, args| {
                    let ctx = FeCtx::cast_ref(&caps[0]);
                    let monad = fe_monad(ctx);
                    let e = Expr::cast_ref(&caps[1]).clone();
                    let body = if args.into_iter().next().and_then(|b| b.unbox()) == Some(1) {
                        fe_children(ctx, &e)
                    } else {
                        monad_pure(monad, Obj::boxed(0))
                    };
                    let k3 = Closure::from_fn_with(
                        vec![caps[0].clone(), caps[1].clone()],
                        1,
                        |caps, _| {
                            let ctx = FeCtx::cast_ref(&caps[0]);
                            // `MonadCache.cache e ()`.
                            let ins = meta_action(
                                vec![fe_cache(ctx).clone(), caps[1].clone()],
                                |_, caps| {
                                    use slean_rt::containers::HashSetExt as _;
                                    let r = FeRef::cast_ref(&caps[0]);
                                    let set: FeCache =
                                        lean_types::externs::init::system::st::r_ref_take(r);
                                    let set = set.insert(Expr::cast_ref(&caps[1]).clone());
                                    let _ =
                                        lean_types::externs::init::system::st::r_ref_put_(r, set);
                                    Ok(Obj::boxed(0))
                                },
                            );
                            lift_meta(fe_lift(ctx), ins)
                        },
                    );
                    monad_bind(monad, body, k3)
                });
            monad_bind(monad, run, k2)
        },
    );
    monad_bind(fe_monad(ctx), lift_meta(fe_lift(ctx), check), k)
}

fn fe_children(ctx: &FeCtx, e: &Expr) -> Obj {
    match e.view() {
        ExprView::ForallE { .. } => fe_visit_binder(ctx, true, lean_obj::LArray::new(), e.clone()),
        ExprView::Lam { .. } => fe_visit_binder(ctx, false, lean_obj::LArray::new(), e.clone()),
        ExprView::LetE { .. } => fe_visit_let(ctx, lean_obj::LArray::new(), e.clone()),
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn, arg);
            let first = fe_visit(ctx, f.clone());
            let k = Closure::from_fn_with(
                vec![ctx.clone().into_obj(), a.clone().into_obj()],
                1,
                |caps, _| fe_visit(FeCtx::cast_ref(&caps[0]), Expr::cast_ref(&caps[1]).clone()),
            );
            monad_bind(fe_monad(ctx), first, k)
        }
        ExprView::Mdata { expr, .. } => fe_visit(ctx, expr.clone()),
        ExprView::Proj { r#struct, .. } => fe_visit(ctx, r#struct.clone()),
        _ => monad_pure(fe_monad(ctx), Obj::boxed(0)),
    }
}

/// `visitForall visit e` / `visitLambda visit e` (`visit fvars e`): each binder domain visited,
/// instantiated with the free variables so far, before `withLocalDecl` adds its variable; then
/// the body.
fn fe_visit_binder(ctx: &FeCtx, forall: bool, fvars: lean_obj::LArray<Expr>, e: Expr) -> Obj {
    let parts = match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } if forall => Some((
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        )),
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } if !forall => Some((
            binder_name.clone(),
            binder_type.clone(),
            body.clone(),
            binder_info,
        )),
        _ => None,
    };
    let Some((n, d, b, bi)) = parts else {
        return fe_visit(ctx, slean_leanobj::instantiate::instantiate_rev(&e, &fvars));
    };
    let d = slean_leanobj::instantiate::instantiate_rev(&d, &fvars);
    let first = fe_visit(ctx, d.clone());
    let k = Closure::from_fn_with(
        vec![
            ctx.clone().into_obj(),
            n.into_obj(),
            d.into_obj(),
            b.into_obj(),
            fvars.into_obj(),
            Obj::boxed(bi as usize),
            Obj::boxed(forall as usize),
        ],
        1,
        |caps, _| {
            let ctx = FeCtx::cast_ref(&caps[0]);
            let bi = binder_info_of(&caps[5]);
            let cont = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[4].clone(),
                    caps[3].clone(),
                    caps[6].clone(),
                ],
                1,
                |caps, args| {
                    let x = Expr::from_obj(args.into_iter().next().expect("the variable"));
                    let fvars = lean_obj::LArray::<Expr>::cast_ref(&caps[1]).clone().push(x);
                    fe_visit_binder(
                        FeCtx::cast_ref(&caps[0]),
                        caps[3].unbox() == Some(1),
                        fvars,
                        Expr::cast_ref(&caps[2]).clone(),
                    )
                },
            );
            with_local_decl(
                fe_ctl(ctx).clone(),
                fe_monad(ctx).clone(),
                Name::cast_ref(&caps[1]).clone(),
                bi,
                Expr::cast_ref(&caps[2]).clone(),
                cont.into_obj(),
                LocalDeclKind::Default,
            )
        },
    );
    monad_bind(fe_monad(ctx), first, k)
}

/// `visitLet visit e` (`visit fvars e`): each let's type and value visited, instantiated with
/// the free variables so far, before `withLetDecl` adds its variable; then the body.
fn fe_visit_let(ctx: &FeCtx, fvars: lean_obj::LArray<Expr>, e: Expr) -> Obj {
    let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        ..
    } = e.view()
    else {
        return fe_visit(ctx, slean_leanobj::instantiate::instantiate_rev(&e, &fvars));
    };
    let d = slean_leanobj::instantiate::instantiate_rev(r#type, &fvars);
    let v = slean_leanobj::instantiate::instantiate_rev(value, &fvars);
    let first = fe_visit(ctx, d.clone());
    let k = Closure::from_fn_with(
        vec![
            ctx.clone().into_obj(),
            decl_name.clone().into_obj(),
            d.into_obj(),
            v.into_obj(),
            body.clone().into_obj(),
            fvars.into_obj(),
        ],
        1,
        |caps, _| {
            let ctx = FeCtx::cast_ref(&caps[0]);
            let second = fe_visit(ctx, Expr::cast_ref(&caps[3]).clone());
            let k2 = Closure::from_fn_with(caps.to_vec(), 1, |caps, _| {
                let ctx = FeCtx::cast_ref(&caps[0]);
                let cont = Closure::from_fn_with(
                    vec![caps[0].clone(), caps[5].clone(), caps[4].clone()],
                    1,
                    |caps, args| {
                        let x = Expr::from_obj(args.into_iter().next().expect("the variable"));
                        let fvars = lean_obj::LArray::<Expr>::cast_ref(&caps[1]).clone().push(x);
                        fe_visit_let(
                            FeCtx::cast_ref(&caps[0]),
                            fvars,
                            Expr::cast_ref(&caps[2]).clone(),
                        )
                    },
                );
                with_let_decl(
                    fe_ctl(ctx).clone(),
                    fe_monad(ctx).clone(),
                    Name::cast_ref(&caps[1]).clone(),
                    Expr::cast_ref(&caps[2]).clone(),
                    Expr::cast_ref(&caps[3]).clone(),
                    cont.into_obj(),
                    false,
                    LocalDeclKind::Default,
                )
            });
            monad_bind(fe_monad(ctx), second, k2)
        },
    );
    monad_bind(fe_monad(ctx), first, k)
}

/// viewSubexpr's context shared by its closures: the caller's `Monad`, `MonadLiftT MetaM`,
/// `MonadControlT MetaM` and `MonadError` dictionaries, and the coordinates (`p.toArray`).
type VsCtx = lean_obj::LArray<Obj>;

fn vs_monad(ctx: &VsCtx) -> &Monad<Obj> {
    Monad::cast_ref(ctx.get(0).unwrap_or_else(|| unreachable!()))
}
fn vs_lift(ctx: &VsCtx) -> &lean_types::init::prelude::MonadLiftT<Obj, Obj> {
    lean_types::init::prelude::MonadLiftT::cast_ref(ctx.get(1).unwrap_or_else(|| unreachable!()))
}
fn vs_ctl(ctx: &VsCtx) -> &MonadControlT<Obj, Obj> {
    MonadControlT::cast_ref(ctx.get(2).unwrap_or_else(|| unreachable!()))
}
fn vs_err(ctx: &VsCtx) -> &lean_types::lean::exception::MonadError<Obj> {
    lean_types::lean::exception::MonadError::cast_ref(ctx.get(3).unwrap_or_else(|| unreachable!()))
}
fn vs_coord(ctx: &VsCtx, i: usize) -> Option<Nat> {
    lean_obj::LArray::<Nat>::cast_ref(ctx.get(4).unwrap_or_else(|| unreachable!()))
        .get(i)
        .cloned()
}

/// `viewSubexpr visit p root` (Lean.Meta.ExprLens), through the caller's dictionaries:
/// `viewAux visit #[] p.toArray.toList root`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.viewSubexpr", erased = [0, 5], boxed, red_arg(x1, x2, x3, x4, x6, x7 borrowed, x8), red_arg_boxed)]
pub fn view_subexpr(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    err: lean_types::lean::exception::MonadError<Obj>,
    visit: Obj,
    p: &Nat,
    root: Expr,
) -> Obj {
    let coords = crate::data::vocab::sub_expr::to_array(p);
    let ctx = lean_obj::LArray::from_vec(vec![
        monad.into_obj(),
        lift.into_obj(),
        ctl.into_obj(),
        err.into_obj(),
        coords.into_obj(),
    ]);
    vs_aux(&ctx, visit, lean_obj::LArray::new(), 0, root)
}

/// `viewAux k fvars coords e` (private, Lean.Meta.ExprLens), through the caller's dictionaries:
/// [`view_subexpr`]'s walk from the given coordinates and free variables (inlined user code, such
/// as `viewSubexpr`'s, calls it by name).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.ExprLens.0.Lean.Meta.viewAux", erased = [0, 5], red_arg(x1, x2, x3, x4, x6, x7, x8, x9))]
pub fn view_aux(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    err: lean_types::lean::exception::MonadError<Obj>,
    k: Obj,
    fvars: lean_obj::LArray<Expr>,
    coords: lean_types::List<Nat>,
    e: Expr,
) -> Obj {
    let coords = lean_obj::LArray::from_vec(coords.iter().cloned().collect::<Vec<Nat>>());
    let ctx = lean_obj::LArray::from_vec(vec![
        monad.into_obj(),
        lift.into_obj(),
        ctl.into_obj(),
        err.into_obj(),
        coords.into_obj(),
    ]);
    vs_aux(&ctx, k, fvars, 0, e)
}

/// `viewAux k fvars (coords[i:]) e`.
fn vs_aux(ctx: &VsCtx, k: Obj, fvars: lean_obj::LArray<Expr>, i: usize, e: Expr) -> Obj {
    let Some(head) = vs_coord(ctx, i) else {
        let e = slean_leanobj::instantiate::instantiate_rev(&e, &fvars);
        return Closure::cast_ref(&k).apply(vec![fvars.into_obj(), e.into_obj()]);
    };
    if head.to_small() == Some(3) {
        // `let y ← inferType (e.instantiateRev fvars)`, then the type's own coordinates with
        // `fun otherFvars => k (fvars ++ otherFvars)`.
        let e = slean_leanobj::instantiate::instantiate_rev(&e, &fvars);
        let infer = meta_action(vec![e.into_obj()], |m, caps| {
            m.infer_type(Expr::cast_ref(&caps[0]).clone())
                .map(Value::into_obj)
        });
        let cont = Closure::from_fn_with(
            vec![
                ctx.clone().into_obj(),
                k,
                fvars.into_obj(),
                Obj::boxed(i + 1),
            ],
            1,
            |caps, args| {
                let y = Expr::from_obj(args.into_iter().next().expect("the type"));
                let k2 = Closure::from_fn_with(
                    vec![caps[1].clone(), caps[2].clone()],
                    2,
                    |caps, args| {
                        let mut args = args.into_iter();
                        let other =
                            lean_obj::LArray::<Expr>::from_obj(args.next().expect("the variables"));
                        let s = args.next().expect("the subexpression");
                        let mut all: Vec<Expr> = lean_obj::LArray::<Expr>::cast_ref(&caps[1])
                            .iter()
                            .cloned()
                            .collect();
                        all.extend(other.iter().cloned());
                        Closure::cast_ref(&caps[0])
                            .apply(vec![lean_obj::LArray::from_vec(all).into_obj(), s])
                    },
                );
                vs_aux(
                    VsCtx::cast_ref(&caps[0]),
                    k2.into_obj(),
                    lean_obj::LArray::new(),
                    caps[3].unbox().unwrap_or(usize::MAX),
                    y,
                )
            },
        );
        let ctx2 = ctx;
        return monad_bind(vs_monad(ctx2), lift_meta(vs_lift(ctx2), infer), cont);
    }
    vs_coord_aux(ctx, k, fvars, i, &head, e)
}

/// `viewCoordAux (fun fvars => viewAux k fvars tail) fvars n e`, `n = coords[i]`: the child at the
/// coordinate (binder bodies under a new local declaration), then the rest of the coordinates.
fn vs_coord_aux(
    ctx: &VsCtx,
    k: Obj,
    fvars: lean_obj::LArray<Expr>,
    i: usize,
    n: &Nat,
    e: Expr,
) -> Obj {
    let throw = |msg: crate::core::rt::message::MessageData| {
        crate::env::exception::throw_error(vs_monad(ctx).clone(), vs_err(ctx).clone(), msg)
    };
    let c = n.to_small();
    if c == Some(3) {
        return throw(crate::m!("Internal: Types should be handled by viewAux"));
    }
    let next = |child: &Expr| vs_aux(ctx, k.clone(), fvars.clone(), i + 1, child.clone());
    // A binder body: `withLocalDecl`/`withLetDecl`, then `viewAux k (fvars.push x) tail b`.
    let under = |b: &Expr, decl: &dyn Fn(Obj) -> Obj| {
        let cont = Closure::from_fn_with(
            vec![
                ctx.clone().into_obj(),
                k.clone(),
                fvars.clone().into_obj(),
                Obj::boxed(i + 1),
                b.clone().into_obj(),
            ],
            1,
            |caps, args| {
                let x = Expr::from_obj(args.into_iter().next().expect("the variable"));
                let fvars = lean_obj::LArray::<Expr>::cast_ref(&caps[2]).clone().push(x);
                vs_aux(
                    VsCtx::cast_ref(&caps[0]),
                    caps[1].clone(),
                    fvars,
                    caps[3].unbox().unwrap_or(usize::MAX),
                    Expr::cast_ref(&caps[4]).clone(),
                )
            },
        );
        decl(cont.into_obj())
    };
    match (c, e.view()) {
        (Some(0), ExprView::App { r#fn, .. }) => next(r#fn),
        (Some(1), ExprView::App { arg, .. }) => next(arg),
        (Some(0), ExprView::Lam { binder_type, .. })
        | (Some(0), ExprView::ForallE { binder_type, .. }) => next(binder_type),
        (
            Some(1),
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            }
            | ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            },
        ) => {
            let y = slean_leanobj::instantiate::instantiate_rev(binder_type, &fvars);
            under(body, &|cont| {
                with_local_decl(
                    vs_ctl(ctx).clone(),
                    vs_monad(ctx).clone(),
                    binder_name.clone(),
                    binder_info,
                    y.clone(),
                    cont,
                    LocalDeclKind::Default,
                )
            })
        }
        (Some(0), ExprView::LetE { r#type, .. }) => next(r#type),
        (Some(1), ExprView::LetE { value, .. }) => next(value),
        (
            Some(2),
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                ..
            },
        ) => {
            let y = slean_leanobj::instantiate::instantiate_rev(r#type, &fvars);
            let a = slean_leanobj::instantiate::instantiate_rev(value, &fvars);
            under(body, &|cont| {
                with_let_decl(
                    vs_ctl(ctx).clone(),
                    vs_monad(ctx).clone(),
                    decl_name.clone(),
                    y.clone(),
                    a.clone(),
                    cont,
                    false,
                    LocalDeclKind::Default,
                )
            })
        }
        (Some(0), ExprView::Proj { r#struct, .. }) => next(r#struct),
        (_, ExprView::Mdata { expr, .. }) => vs_coord_aux(ctx, k, fvars, i, n, expr.clone()),
        _ => throw(crate::m!(
            "Invalid coordinate ",
            crate::core::rt::message::of_format(
                lean_types::init::data::format::basic::Format::text(
                    slean_init::core_data::init::data::repr::nat_repr_fast(n.clone())
                )
            ),
            " for ",
            crate::core::rt::message::of_expr(&e)
        )),
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
        fn f_l_private_lean_meta_basic_0_lean_meta_config_tokey(a0: &lean_obj::Obj) -> u64 = "l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey";
    }
    /// `Lean.Meta.CanUnfoldPredicateConfig.atMatcher`
    #[lean_obj::lean_export(
        "Lean.Meta.CanUnfoldPredicateConfig.atMatcher",
        module = "Lean.Meta.Basic"
    )]
    pub fn c_l_lean_meta_canunfoldpredicateconfig_atmatcher() -> u8 {
        1u8
    }
    /// `Lean.Meta.CanUnfoldPredicateConfig.default`
    #[lean_obj::lean_export(
        "Lean.Meta.CanUnfoldPredicateConfig.default",
        module = "Lean.Meta.Basic"
    )]
    pub fn c_l_lean_meta_canunfoldpredicateconfig_default() -> u8 {
        0u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instImpl._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24", module = "Lean.Meta.Basic")] pub c_l_lean_meta_instimpl_00_x40_lean_meta_basic_383016249_hygctx_hyg_24 "Lean.Meta.instImpl._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24" = {
        let v987_x_1 = s("FunInfo");
        let v987_x_2 = c_l_lean_meta_instimpl_closed_1_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        let v987_x_3 = c_l_lean_meta_instimpl_closed_0_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        f_l_lean_name_mkstr3(v987_x_3.clone(), v987_x_2.clone(), v987_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instimpl_closed_0_00_x40_lean_meta_basic_383016249_hygctx_hyg_24 "Lean.Meta.instImpl._closed_0._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instimpl_closed_1_00_x40_lean_meta_basic_383016249_hygctx_hyg_24 "Lean.Meta.instImpl._closed_1._@.Lean.Meta.Basic.383016249._hygCtx._hyg.24" = { s("Meta") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instinhabitedconfig_default_closed_0 "Lean.Meta.instInhabitedConfig.default._closed_0" = {
        let x_1 = 2u8;
        let x_2 = 0u8;
        let x_3 = 1u8;
        let x_4 = 1u8;
        let x_5 = 0u8;
        ctor(0, [], 20).u8(0, x_5).u8(1, x_5).u8(2, x_5).u8(3, x_5).u8(4, x_5).u8(5, x_4).u8(6, x_4).u8(7, x_5).u8(8, x_4).u8(9, x_3).u8(10, x_2).u8(11, x_4).u8(12, x_4).u8(13, x_4).u8(14, x_1).u8(15, x_4).u8(16, x_4).u8(17, x_4).u8(18, x_4).u8(19, x_5).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instInhabitedConfigWithKey", module = "Lean.Meta.Basic")] pub c_l_lean_meta_instinhabitedconfigwithkey "Lean.Meta.instInhabitedConfigWithKey" = { c_l_lean_meta_instinhabitedconfigwithkey_private_1_closed_1() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instInhabitedConfigWithKey._private_1", module = "Lean.Meta.Basic")] pub c_l_lean_meta_instinhabitedconfigwithkey_private_1 "Lean.Meta.instInhabitedConfigWithKey._private_1" = { c_l_lean_meta_instinhabitedconfigwithkey_private_1_closed_1() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instinhabitedconfigwithkey_private_1_closed_1 "Lean.Meta.instInhabitedConfigWithKey._private_1._closed_1" = {
        let v988_x_1 = c_l_lean_meta_instinhabitedconfig_default_closed_0();
        let x_1 = f_l_private_lean_meta_basic_0_lean_meta_config_tokey(&v988_x_1);
        let x_2 = c_l_lean_meta_instinhabitedconfig_default_closed_0();
        ctor(0, [x_2.clone()], 8).u64(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instTypeNameFunInfo", module = "Lean.Meta.Basic")] pub c_l_lean_meta_insttypenamefuninfo "Lean.Meta.instTypeNameFunInfo" = { c_l_lean_meta_instimpl_00_x40_lean_meta_basic_383016249_hygctx_hyg_24() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.373817412._hygCtx._hyg.13", module = "Lean.Meta.Basic")] pub c_l_private_lean_meta_basic_0_lean_meta_instimpl_00_x40_lean_meta_basic_373817412_hygctx_hyg_13 "_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.373817412._hygCtx._hyg.13" = {
        let v2118_x_1 = s("RealizeValueResult");
        let v2116_x_1 = c_l_lean_meta_instimpl_closed_1_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        let v2115_x_1 = c_l_lean_meta_instimpl_closed_0_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        let v2114_x_1 = nat(0);
        let v2113_x_1 = s("Basic");
        let v2111_x_1 = c_l_lean_meta_instimpl_closed_1_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        let v2110_x_1 = c_l_lean_meta_instimpl_closed_0_00_x40_lean_meta_basic_383016249_hygctx_hyg_24();
        let v2109_x_1 = s("_private");
        let v2109_x_2 = boxed(0);
        let v2110_x_2 = f_l_lean_name_str_override(v2109_x_2.clone(), v2109_x_1.clone());
        let v2111_x_2 = f_l_lean_name_str_override(v2110_x_2.clone(), v2110_x_1.clone());
        let v2113_x_2 = f_l_lean_name_str_override(v2111_x_2.clone(), v2111_x_1.clone());
        let v2114_x_2 = f_l_lean_name_str_override(v2113_x_2.clone(), v2113_x_1.clone());
        let v2115_x_2 = f_l_lean_name_num_override(v2114_x_2.clone(), v2114_x_1.clone());
        let v2116_x_2 = f_l_lean_name_str_override(v2115_x_2.clone(), v2115_x_1.clone());
        let v2118_x_2 = f_l_lean_name_str_override(v2116_x_2.clone(), v2116_x_1.clone());
        f_l_lean_name_str_override(v2118_x_2.clone(), v2118_x_1.clone())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "generic/derived.rs"]
pub mod derived;
