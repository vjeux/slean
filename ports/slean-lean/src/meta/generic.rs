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
use crate::data::monad::Dict;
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

// The action or the continuation a wrapper runs inside: it runs once and is given up as it starts, so
// that what it alone holds (a `StateT`'s state) is its own to update in place (spec 002 FR34).

type Inner<'k> = Box<dyn FnOnce(&mut MetaM<'_>) -> MetaResult<Obj> + 'k>;
type Inner1<'k> = Box<dyn FnOnce(&mut MetaM<'_>, Obj) -> MetaResult<Obj> + 'k>;
type Inner2<'k> = Box<dyn FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<Obj> + 'k>;

/// A `MetaM` wrapper of an action: its captured Lean values, then the action to run inside.
type Wrap = Arc<dyn Fn(&mut MetaM<'_>, &[Obj], Inner<'_>) -> MetaResult<Obj> + Send + Sync>;

/// A `MetaM` wrapper of a continuation of one argument.
type Wrap1 = Arc<dyn Fn(&mut MetaM<'_>, &[Obj], Inner1<'_>) -> MetaResult<Obj> + Send + Sync>;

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

/// Runs the Lean `MetaM` action `a`, which is given up.
pub(crate) fn run(m: &mut MetaM<'_>, a: Obj) -> MetaResult<Obj> {
    let r = Closure::from_obj(a).into_call(m, Vec::new());
    r.map_err(Exception::from_obj)
}

/// This application's references to a closure's captures, taken out of `caps`.
fn take_all(caps: &mut [Obj]) -> impl Iterator<Item = Obj> + '_ {
    caps.iter_mut().map(Obj::take)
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
        let mut acaps = vec![rib.into_apply2(Obj::boxed(0), fcaps[0].take())];
        acaps.extend(take_all(&mut fcaps[1..]));
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let action = acaps[0].take();
            g(m, &acaps[1..], Box::new(|m| run(m, action))).map_err(Value::into_obj)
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
        let mut acaps = args;
        acaps.extend(take_all(fcaps));
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let rib = Closure::from_obj(acaps[0].take());
            let k = Closure::from_obj(acaps[1].take());
            let inner =
                |m: &mut MetaM<'_>, b| run(m, rib.into_apply2(Obj::boxed(0), k.into_apply1(b)));
            g(m, &acaps[2..], Box::new(inner)).map_err(Value::into_obj)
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
    k: Inner1<'_>,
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

/// `mapMetaM f x` with `f` a Lean `∀ {α}, MetaM α → MetaM α`.
pub fn map_meta_m_e(ctl: MonadControlT<Obj, Obj>, monad: Monad<Obj>, f: Obj, x: Obj) -> Obj {
    let g = Closure::from_fn_with(vec![f, x], 1, |caps, args| {
        let rib = Closure::from_obj(args.into_iter().next().expect("runInBase"));
        let action = rib.into_apply2(Obj::boxed(0), caps[1].take());
        Closure::from_obj(caps[0].take()).into_apply2(Obj::boxed(0), action)
    });
    control_at(&ctl, &monad, g)
}

/// `liftMetaM x`: `liftM x` through the `MonadLiftT MetaM m` dictionary (a one-field class,
/// unboxed to its `monadLift`).
pub fn lift_meta_m(lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
    Closure::from_obj(lift.into_obj()).into_apply2(Obj::boxed(0), x)
}

/// A `MetaM` wrapper of a continuation of a telescope's free variables and body.
type Wrap2 = Arc<dyn Fn(&mut MetaM<'_>, &[Obj], Inner2<'_>) -> MetaResult<Obj> + Send + Sync>;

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
        let mut acaps = args;
        acaps.extend(take_all(fcaps));
        let g = g.clone();
        Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, move |m, acaps, _| {
            let rib = Closure::from_obj(acaps[0].take());
            let k = Closure::from_obj(acaps[1].take());
            let inner = |m: &mut MetaM<'_>, xs: &[Expr], b: Expr| {
                let xs = lean_obj::LArray::from_vec(xs.to_vec());
                let kb = k.into_apply2(xs.into_obj(), b.into_obj());
                run(m, rib.into_apply2(Obj::boxed(0), kb))
            };
            g(m, &acaps[2..], Box::new(inner)).map_err(Value::into_obj)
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
pub fn lambda_telescope(
    ctl: MonadControlT<Obj, Obj>,
    monad: Monad<Obj>,
    e: Expr,
    k: Obj,
    cleanup: bool,
) -> Obj {
    lambda_telescope_with(ctl, monad, e, k, true, false, true, false, None, cleanup)
}

/// `bind x f` through a `Monad` dictionary.
pub fn monad_bind(monad: &Monad<Obj>, x: Obj, f: Closure) -> Obj {
    let bind = Closure::from_obj(dict_field(monad.obj(), 1));
    bind.into_apply4(Obj::boxed(0), Obj::boxed(0), x, f.into_obj())
}

/// `pure a` through a `Monad` dictionary (`toApplicative.toPure`, a one-field class).
pub fn monad_pure(monad: &Monad<Obj>, a: Obj) -> Obj {
    Closure::from_obj(dict_field(&dict_field(monad.obj(), 0), 1)).into_apply(vec![Obj::boxed(0), a])
}

/// `monadLift x` through a `MonadLiftT MetaM n` dictionary.
fn lift_meta(lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
    Closure::cast_ref(lift.obj()).apply(vec![Obj::boxed(0), x])
}

type DeclInfos =
    lean_obj::LArray<lean_types::Prod<Name, lean_types::Prod<lean_types::Boxed<BinderInfo>, Obj>>>;

/// `withLocalDecls.loop acc`: the next declaration's type built by its Lean constructor from
/// the variables so far (in `n`), then `withLocalDecl`; `k acc` once all are declared.
fn with_local_decls_loop(
    ctl: &MonadControlT<Obj, Obj>,
    monad: &Monad<Obj>,
    infos: &DeclInfos,
    k: Obj,
    kind: LocalDeclKind,
    acc: lean_obj::LArray<Expr>,
) -> Obj {
    let i = acc.len();
    let Some(info) = infos.get(i).cloned() else {
        return Closure::from_obj(k).into_apply1(acc.into_obj());
    };
    let ty_n = Closure::cast_ref(info.snd().snd()).apply(vec![acc.clone().into_obj()]);
    let cont = Closure::from_fn_with(
        vec![
            ctl.clone().into_obj(),
            monad.clone().into_obj(),
            infos.clone().into_obj(),
            k,
            acc.into_obj(),
            info.into_obj(),
        ],
        1,
        move |caps, args| {
            let ty = Expr::from_obj(args.into_iter().next().expect("the type"));
            let mut taken = take_all(caps);
            let mut next = || taken.next().expect("a capture");
            let (ctl, monad, infos, k, acc) = (next(), next(), next(), next(), next());
            let info = lean_types::Prod::<Name, lean_types::Prod<lean_types::Boxed<BinderInfo>, Obj>>::from_obj(next());
            let kk = Closure::from_fn_with(
                vec![ctl.clone(), monad.clone(), infos, k, acc],
                1,
                move |caps, args| {
                    let x = Expr::from_obj(args.into_iter().next().expect("the new variable"));
                    let acc = lean_obj::LArray::<Expr>::from_obj(caps[4].take()).push(x);
                    let k = caps[3].take();
                    with_local_decls_loop(
                        MonadControlT::cast_ref(&caps[0]),
                        Monad::cast_ref(&caps[1]),
                        DeclInfos::cast_ref(&caps[2]),
                        k,
                        kind,
                        acc,
                    )
                },
            );
            with_local_decl(
                MonadControlT::from_obj(ctl),
                Monad::from_obj(monad),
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
    with_local_decls_loop(&ctl, &monad, &infos, k, kind, lean_obj::LArray::new())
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

// v4.37 keeps the instance names in a `DeclKeyedMap`: `Instances.erase` is held there.

/// `Meta.forEachSorryM e fn`: Lean's `forEachExpr'` (ForEachExpr is not swapped) visiting `e`,
/// with `fn` on each sorry (`getSorry?`) and no descent below it.
pub fn for_each_sorry_m(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    e: Expr,
    f: Obj,
) -> Obj {
    let visit = Closure::from_fn_with(vec![monad.clone().into_obj(), f], 1, |caps, args| {
        let f = caps[1].take();
        let e = Expr::from_obj(args.into_iter().next().expect("the subterm"));
        let monad = Monad::cast_ref(&caps[0]);
        match crate::meta::sorry::get_sorry_q(&e) {
            Some(s) => {
                let fs = Closure::from_obj(f).into_apply1(s.into_obj());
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
                caps[3].take(),
            )
        },
    );
    declaration_for_expr_m(monad, decl, g.into_obj())
}

/// `decl.forExprM f`: `decl.foldExprM (fun _ a => f a) ()`.
fn declaration_for_expr_m(
    monad: Monad<Obj>,
    decl: lean_types::lean::declaration::Declaration,
    f: Obj,
) -> Obj {
    let f = Closure::from_fn_with(vec![f], 2, |caps, mut args| {
        Closure::from_obj(caps[0].take()).into_apply1(args.remove(1))
    });
    crate::data::util::sorry::declaration_fold_expr_m(monad, decl, f.into_obj(), Obj::boxed(0))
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

/// `assert! us.length == cinfo.levelParams.length` of `instantiateStructDefaultValueFn?` that fails:
/// its report, and the function's default in every monad, `none`.
pub fn default_value_levels_differ() -> lean_types::Option<Expr> {
    crate::data::panic::panic_with_pos(
        lean_types::Option::none(),
        "Lean.Meta.Structure",
        "Lean.Meta.instantiateStructDefaultValueFn?",
        202,
        2,
        "assertion violation: us.length == cinfo.levelParams.length\n  ",
    )
}

/// The action `inferType e`, lifted by the `MonadLiftT MetaM n` dictionary `lift`.
fn infer_type_in(lift: &Obj, e: Obj) -> Obj {
    let act = meta_action(vec![e], |m, caps| {
        m.infer_type(Expr::cast_ref(&caps[0]).clone())
            .map(Value::into_obj)
    });
    lift_meta(Value::cast_ref(lift), act)
}

/// The action `isDefEq t s`, lifted.
fn is_def_eq_in(lift: &Obj, t: Obj, s: Obj) -> Obj {
    let act = meta_action(vec![t, s], |m, caps| {
        let (t, s) = (Expr::cast_ref(&caps[0]), Expr::cast_ref(&caps[1]));
        m.is_def_eq(t.clone(), s.clone())
            .map(|same| Obj::boxed(same as usize))
    });
    lift_meta(Value::cast_ref(lift), act)
}

fn no_value() -> Obj {
    lean_types::Option::<Obj>::none().into_obj()
}

/// `instantiateStructDefaultValueFn?.go? usedFields e`, over captures that begin with `[inst, lift, fieldVal?]`: each leading lambda's
/// field value from the Lean `fieldVal?` (in `n`), kept only when its type is defeq to the binder's; the body, without an outer
/// `id _ a`, with the fields used.
fn struct_default_go(
    c: &[Obj],
    used: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    e: Expr,
) -> Obj {
    let d = Dict::of(&c[0]);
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
        return d.pure(lean_types::Option::some(lean_types::Prod::new(used, r)).into_obj());
    };
    let val = Closure::cast_ref(&c[2]).apply1(binder_name.clone().into_obj());
    let mut caps = c[..3].to_vec();
    caps.extend([
        used.into_obj(),
        binder_name.clone().into_obj(),
        binder_type.clone().into_obj(),
        body.clone().into_obj(),
    ]);
    d.bind_with(val, caps, |c, val| {
        let d = Dict::of(&c[0]);
        let Some(val) = lean_types::Option::<Obj>::cast_ref(&val).get().cloned() else {
            return d.pure(no_value());
        };
        let ty = infer_type_in(&c[1], val.clone());
        let mut caps = c.to_vec();
        caps.push(val);
        d.bind_with(ty, caps, |c, ty| {
            let same = is_def_eq_in(&c[1], ty, c[5].clone());
            Dict::of(&c[0]).bind_with(same, c.to_vec(), |c, same| {
                use slean_rt::containers::TreeSetExt as _;
                if same.unbox() != Some(1) {
                    return Dict::of(&c[0]).pure(no_value());
                }
                let (name, val) = (Name::cast_ref(&c[4]).clone(), Expr::cast_ref(&c[7]));
                let b = slean_leanobj::instantiate::instantiate1(Expr::cast_ref(&c[6]), val);
                let fixed = c[..3].to_vec();
                let used: lean_types::lean_std::data::tree_set::basic::TreeSet<Name> =
                    Value::from_obj(c[3].take());
                let used = used.insert(slean_rt::containers::name::quick_cmp, name);
                struct_default_go(&fixed, used, b)
            })
        })
    })
}

names! {
    N_ID = "id";
}

/// `instantiateStructDefaultValueFn? defaultFn levels? params fieldVal?`, through the caller's dictionaries, each step of Lean's a step
/// of the caller's monad: `getConstInfo`, the levels (fresh universe metavariables unless given), the value instantiated and applied to
/// `params` (each checked by defeq when the levels were not given; `none` at a non-lambda), then `go?` over the field lambdas.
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
    use crate::data::monad::{done, go_on, state, state_parts};
    use lean_types::lean::declaration::ConstantInfo;
    type Levels = lean_types::List<Level>;
    let d = Dict::new(&monad);
    let info = crate::env::monad_env::get_const_info(monad.clone(), env_inst, err, default_fn);
    let caps = vec![
        monad.into_obj(),
        lift.into_obj(),
        field_val,
        levels.into_obj(),
        params.into_obj(),
    ];
    d.bind_with(info, caps, |c, info| {
        let d = Dict::of(&c[0]);
        // `levels?.getDM (mkFreshLevelMVarsFor cinfo)`
        let us = match lean_types::Option::<Obj>::cast_ref(&c[3]).get() {
            Some(us) => d.pure(us.clone()),
            None => {
                let act = meta_action(vec![info.clone()], |m, caps| {
                    let info = ConstantInfo::cast_ref(&caps[0]);
                    Ok(crate::meta::meta_basic::mk_fresh_level_mvars_for(m, info).into_obj())
                });
                lift_meta(Value::cast_ref(&c[1]), act)
            }
        };
        let mut caps = c.to_vec();
        caps.push(info);
        d.bind_with(us, caps, |c, us| {
            let d = Dict::of(&c[0]);
            let of = crate::data::vocab::declaration::level_params(ConstantInfo::cast_ref(&c[5]));
            if Levels::cast_ref(&us).iter().count() != of.iter().count() {
                // (the report, and the default in every monad: `pure none`)
                return d.pure(default_value_levels_differ().into_obj());
            }
            let act = meta_action(vec![c[5].clone(), us], |m, caps| {
                let info = ConstantInfo::cast_ref(&caps[0]);
                let us = Levels::cast_ref(&caps[1]).clone();
                crate::env::core_m_ops::instantiate_value_level_params(
                    m.core_mut(),
                    info,
                    us,
                    false,
                )
                .map(Value::into_obj)
            });
            let val = lift_meta(Value::cast_ref(&c[1]), act);
            d.bind_with(val, c[..5].to_vec(), |c, val| {
                let d = Dict::of(&c[0]);
                let params = lean_obj::LArray::<Obj>::from_obj(c[4].clone());
                let caps = vec![c[1].clone(), c[3].clone()];
                let all = d.for_with(params, state(None, val), caps, |d, c, param, s| {
                    let (_, val) = state_parts(s);
                    let ExprView::Lam {
                        binder_type, body, ..
                    } = Expr::cast_ref(&val).view()
                    else {
                        return d.pure(done(state(Some(no_value()), val)));
                    };
                    let applied = |body: &Expr, param: &Obj| {
                        let val =
                            slean_leanobj::instantiate::instantiate1(body, Expr::cast_ref(param));
                        go_on(state(None, val.into_obj()))
                    };
                    if lean_types::Option::<Obj>::cast_ref(&c[1]).get().is_some() {
                        return d.pure(applied(body, &param));
                    }
                    let ty = infer_type_in(&c[0], param.clone());
                    let caps = vec![
                        d.inst(),
                        c[0].clone(),
                        binder_type.clone().into_obj(),
                        body.clone().into_obj(),
                        param,
                        val.clone(),
                    ];
                    d.bind_with(ty, caps, move |c, ty| {
                        let same = is_def_eq_in(&c[1], ty, c[2].clone());
                        Dict::of(&c[0]).bind_with(same, c.to_vec(), move |c, same| {
                            Dict::of(&c[0]).pure(match same.unbox() {
                                Some(1) => applied(Expr::cast_ref(&c[3]), &c[4]),
                                _ => done(state(Some(no_value()), c[5].take())),
                            })
                        })
                    })
                });
                d.bind_with(all, c[..3].to_vec(), |c, s| {
                    let (r, val) = state_parts(s);
                    match r {
                        Some(r) => Dict::of(&c[0]).pure(r),
                        None => {
                            let used = slean_rt::containers::TreeSetExt::empty();
                            struct_default_go(c, used, Expr::from_obj(val))
                        }
                    }
                })
            })
        })
    })
}

/// forEachExpr' context shared by its closures: the caller's `Monad`, the `MonadLiftT (ST IO.RealWorld)` that `forEachExpr'` makes
/// ([`lift_st_by_meta`]), the caller's `MonadControlT MetaM`, `fn`, and the cache reference (`MonadCacheT Expr Unit`).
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
fn fe_cache(ctx: &FeCtx) -> &FeRef {
    FeRef::cast_ref(ctx.get(4).unwrap_or_else(|| unreachable!()))
}

type FeCache = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Obj>;
type FeRef = lean_types::init::system::st::Ref<Obj, Obj>;

/// `MonadLiftT (ST IO.RealWorld) m` as `forEachExpr'` makes it of the caller's `MonadLiftT MetaM m`: `fun x => liftM (m := MetaM) (liftM x)`.
fn lift_st_by_meta(
    lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> lean_types::init::prelude::MonadLiftT<Obj, Obj> {
    let by = Closure::from_fn_with(vec![lift.clone().into_obj()], 2, |caps, mut args| {
        let act = meta_action(vec![args.remove(1)], |_, caps| {
            Ok(Closure::cast_ref(&caps[0]).apply1(Obj::boxed(0)))
        });
        lift_meta(Value::cast_ref(&caps[0]), act)
    });
    Value::from_obj(by.into_obj())
}

/// `forEachExpr' input fn` (Lean.Meta.ForEachExpr), through the caller's dictionaries: `visit input |>.run`, a fresh expression cache
/// in a reference around the walk (`StateRefT'.run'`).
pub fn for_each_expr_prime(
    monad: Monad<Obj>,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    ctl: MonadControlT<Obj, Obj>,
    input: Expr,
    f: Obj,
) -> Obj {
    use slean_rt::containers::HashMapExt as _;
    let lift = lift_st_by_meta(&lift);
    let caps = vec![
        monad.clone().into_obj(),
        lift.clone().into_obj(),
        ctl.into_obj(),
        f,
        input.into_obj(),
    ];
    let walk = Closure::from_fn_with(caps, 1, |caps, mut args| {
        let mut ctx: Vec<Obj> = take_all(&mut caps[..4]).collect();
        ctx.push(args.remove(0));
        fe_visit(
            &lean_obj::LArray::from_vec(ctx),
            Expr::cast_ref(&caps[4]).clone(),
        )
    });
    let cache = FeCache::empty().into_obj();
    slean_init::core_data::init::control::state_ref::run_prime(monad, lift, walk.into_obj(), cache)
}

/// `forEachExpr'.visit e`: `checkCache e` around `fn e` and, when it says so, the children
/// (binders through visitForall/visitLambda/visitLet, which create the free variables).
fn fe_visit(ctx: &FeCtx, e: Expr) -> Obj {
    use slean_init::system::init::control::state_ref;
    use slean_rt::containers::HashMapExt as _;
    let d = Dict::new(fe_monad(ctx));
    // `MonadCache.findCached? e`: `do let c ← getCache; pure (c.get? e)`
    let cache = state_ref::get(fe_lift(ctx).clone(), fe_cache(ctx));
    let found = d.bind_with(cache, vec![d.inst(), e.clone().into_obj()], |c, cache| {
        let b = FeCache::cast_ref(&cache)
            .get(Expr::cast_ref(&c[1]))
            .cloned();
        Dict::of(&c[0]).pure(lean_types::Option::from_option(b).into_obj())
    });
    d.bind_with(
        found,
        vec![ctx.clone().into_obj(), e.into_obj()],
        |c, found| {
            let ctx = FeCtx::cast_ref(&c[0]);
            let d = Dict::new(fe_monad(ctx));
            if let Some(b) = lean_types::Option::<Obj>::cast_ref(&found).get() {
                return d.pure(b.clone());
            }
            let run = Closure::cast_ref(fe_fn(ctx)).apply1(c[1].clone());
            let body = d.bind_with(run, c.to_vec(), |c, below| {
                let ctx = FeCtx::cast_ref(&c[0]);
                match below.unbox() {
                    Some(1) => fe_children(ctx, Expr::cast_ref(&c[1])),
                    _ => monad_pure(fe_monad(ctx), Obj::boxed(0)),
                }
            });
            d.bind_with(body, c.to_vec(), |c, b| {
                let e = c[1].take();
                let ctx = FeCtx::cast_ref(&c[0]);
                // `MonadCache.cache e b`: `modify fun s => s.insert e b`
                let put = Closure::from_fn_with(vec![e, b.clone()], 1, |c, mut args| {
                    let (e, b) = (Expr::from_obj(c[0].take()), c[1].take());
                    let cache = FeCache::from_obj(args.remove(0)).insert(e, b);
                    lean_types::Prod::<Obj, Obj>::new(Obj::boxed(0), cache.into_obj()).into_obj()
                });
                let put =
                    state_ref::modify_get(fe_lift(ctx).clone(), put.into_obj(), fe_cache(ctx));
                let d = Dict::new(fe_monad(ctx));
                d.bind_with(put, vec![d.inst(), b], |c, _| {
                    Dict::of(&c[0]).pure(c[1].take())
                })
            })
        },
    )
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
            let (b, fvars, forall) = (caps[3].take(), caps[4].take(), caps[6].take());
            let ctx = FeCtx::cast_ref(&caps[0]);
            let bi = binder_info_of(&caps[5]);
            let cont =
                Closure::from_fn_with(vec![caps[0].clone(), fvars, b, forall], 1, |caps, args| {
                    let x = Expr::from_obj(args.into_iter().next().expect("the variable"));
                    let fvars = lean_obj::LArray::<Expr>::cast_ref(&caps[1]).clone().push(x);
                    fe_visit_binder(
                        FeCtx::cast_ref(&caps[0]),
                        caps[3].unbox() == Some(1),
                        fvars,
                        Expr::cast_ref(&caps[2]).clone(),
                    )
                });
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
                let (body, fvars) = (caps[4].take(), caps[5].take());
                let ctx = FeCtx::cast_ref(&caps[0]);
                let cont =
                    Closure::from_fn_with(vec![caps[0].clone(), fvars, body], 1, |caps, args| {
                        let x = Expr::from_obj(args.into_iter().next().expect("the variable"));
                        let fvars = lean_obj::LArray::<Expr>::cast_ref(&caps[1]).clone().push(x);
                        fe_visit_let(
                            FeCtx::cast_ref(&caps[0]),
                            fvars,
                            Expr::cast_ref(&caps[2]).clone(),
                        )
                    });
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
