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
