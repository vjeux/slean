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

use crate::basic::{MetaM, MetaOps as _};
use crate::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::control::basic::MonadControlT;
use lean_types::init::prelude::{Monad, Name};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::local_context::{LocalContext, LocalDecl, LocalDeclKind};
use lean_types::lean::metavar_context::{LocalInstance, MetavarContext};
use lean_types::monad::MetaFamily;
use slean_core::rt::views::*;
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
fn dict_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance structure").field(i).clone()
}

/// `controlAt MetaM f` through the dictionaries: Lean's `controlAt` with the monad's `bind`
/// (`Monad.toBind`, the one-field `Bind` class unboxed to its function).
fn control_at(ctl: &MonadControlT<Obj, Obj>, monad: &Monad<Obj>, f: Closure) -> Obj {
    lean_calls::init::control::basic::control_at(
        ctl.clone(),
        Value::from_obj(dict_field(monad.obj(), 1)),
        f.into_obj(),
    )
}

/// Runs the Lean `MetaM` action `a`.
fn run(m: &mut MetaM<'_>, a: &Obj) -> MetaResult<Obj> {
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
    let lctx = crate::imports::local_context_mk_local_decl(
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
    let ctx = f(slean_core::rt::core_m::copy_of(m.context()));
    m.with_meta_ctx(&ctx, k)
}

/// `withConfig f x` with `f` a Rust update of the configuration: `{ ctx with keyedConfig :=
/// { config := f ctx.config } }` (the key recomputed).
fn with_config_mod<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::meta::basic::Config) -> lean_types::lean::meta::basic::Config,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
    with_ctx_mod(
        m,
        |ctx| {
            let cfg = f(ctx.keyed_config().config().clone());
            ctx.with_keyed_config(crate::imports::config_to_config_with_key(cfg))
        },
        k,
    )
}

/// `withTransparency mode x`.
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
pub fn with_default(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Default,
        x,
    )
}

/// `withReducible x`.
pub fn with_reducible(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Reducible,
        x,
    )
}

/// `withReducibleAndInstances x`.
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
pub fn with_implicit(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    with_transparency(
        ctl,
        monad,
        lean_types::init::meta_types::TransparencyMode::Implicit,
        x,
    )
}

/// `withAtLeastTransparency mode x`.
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
        Arc::new(move |m, _, k| crate::imports::with_at_least_transparency(m, mode, k)),
    )
}

/// `withConfig f x` (`f` a Lean `Config → Config`).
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
pub fn with_tracking_zeta_delta(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj) -> Obj {
    map_meta_m(
        &ctl,
        &monad,
        x,
        Vec::new(),
        Arc::new(|m, _, k| crate::closure::with_tracking_zeta_delta(m, k)),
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
        let empty = lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone();
        m.state().update(|s| s.with_cache(empty));
    }
    let r = k(m);
    m.state().update(|s| s.with_cache(saved));
    r
}

/// `withFreshCache x`: an empty cache, the old one put back.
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
                    let kc = crate::basic_state::exports::config_with_key_with_can_unfold_at_matcher_pred(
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
pub fn map1_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, k: Obj) -> Obj {
    map_n_meta_m(&ctl, &monad, f, k, 1)
}

/// `map2MetaM f k`.
pub fn map2_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, k: Obj) -> Obj {
    map_n_meta_m(&ctl, &monad, f, k, 2)
}

/// `map3MetaM f k`.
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
pub fn map_error(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, x: Obj, f: Obj) -> Obj {
    control_at_action(&ctl, &monad, vec![x], vec![f], |m, xs, caps| {
        crate::scoped::map_error_imp(m, xs[0].clone(), caps[0].clone())
    })
}

/// `prependError msg x`: `mapError x fun e => m!"{msg}{indentD e}"`.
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
        slean_core::m!(msg, slean_core::rt::message::indent_d(e)).into_obj()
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
            crate::imports::meta_modify_env(m, |_| env.clone());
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
            crate::imports::lambda_telescope_imp(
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
    crate::binding::exports::mk_let_fvars(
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
    crate::binding::mk_lambda_fvars(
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
    crate::basic_misc::replace_fvars_m(
        m,
        b,
        lean_obj::LArray::<Expr>::cast_ref(&caps[0]),
        lean_obj::LArray::<Expr>::cast_ref(&caps[1]),
    )
}

/// `mapLetDecl name type val k nondep kind usedLetOnly`: `withLetDecl` whose continuation
/// abstracts the new variable out of `k x` with `mkLetFVars`.
#[allow(clippy::too_many_arguments)]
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
