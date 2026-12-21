//! The kernel entry points the elaborator calls (`kernel/environment.cpp`'s `lean_add_decl*`
//! and `library/elab_environment.cpp`'s `lean_elab_add_decl*`, `lean_kernel_*` of Lean
//! v4.36.0), replacing the C++ originals; export!'s native form makes their C entries over safe
//! functions (spec 003 DEC-4).

use crate::environment::Environment;
use crate::exception::{R, except_ok};
use crate::interrupt::Scopes;
use crate::nbe_bridge::Query;
use lean_obj::{Obj, Value as _};
use lean_types::lean::declaration::Declaration;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

lean_obj::import! {
    fn lean_elab_environment_to_kernel_env(env: Obj) -> Obj = "lean_elab_environment_to_kernel_env";
}

lean_obj::import! {
    fn lean_elab_environment_update_base_after_kernel_add(env: Obj, kenv: Obj) -> Obj =
        "lean_elab_environment_update_base_after_kernel_add";
}

lean_obj::export! {
    native fn lean_add_decl(env: Obj, max_heartbeat: usize, max_rec_depth: usize, decl: &Obj, opt_cancel_tk: &Obj) -> Obj = crate::ffi::add_decl_checked;
    native fn lean_add_decl_without_checking(env: Obj, decl: &Obj) -> Obj = crate::ffi::add_decl_without_checking;
    native fn lean_elab_add_decl(env: Obj, max_heartbeat: usize, max_rec_depth: usize, decl: &Obj, opt_cancel_tk: &Obj) -> Obj = crate::ffi::elab_add_decl_checked;
    native fn lean_elab_add_decl_without_checking(env: Obj, decl: &Obj) -> Obj = crate::ffi::elab_add_decl_without_checking;
    native fn lean_kernel_is_def_eq(obj_env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj = crate::ffi::kernel_is_def_eq;
    native fn lean_kernel_whnf(obj_env: Obj, lctx: Obj, a: Obj) -> Obj = crate::ffi::kernel_whnf;
    native fn lean_kernel_check(obj_env: Obj, lctx: Obj, a: Obj) -> Obj = crate::ffi::kernel_check;
    native fn lean_mk_cases_on(env: Obj, n: &Obj) -> Obj = crate::ffi::mk_cases_on;
    native fn lean_internal_get_believer_trust_level(u: Obj) -> u32 = crate::ffi::believer_trust_level;
}

/// `LEAN_BELIEVER_TRUST_LEVEL`.
const BELIEVER_TRUST_LEVEL: u32 = 1024;

/// The reason a declaration is added without a check that only this module makes (spec 014 FR80):
/// Lean asked for the addition without checking (`addDeclWithoutChecking`, the elaborator's
/// additions of what it already checked; `lean_add_decl_without_checking`).
pub(crate) struct WithoutChecking(());

impl crate::environment::Unchecked for WithoutChecking {}

/// `catch_kernel_exceptions`: `Except.ok r` or `Except.error ex`.
fn catch(r: R<Obj>) -> Obj {
    match r {
        Ok(a) => except_ok(&a),
        Err(e) => e.into_except(),
    }
}

/// The token of an `Option IO.CancelToken`.
fn cancel_tk(opt: &Obj) -> Option<&Obj> {
    lean_types::Option::<Obj>::cast_ref(opt).get()
}

/// `elab_environment::to_kernel_env`.
fn to_kernel_env(elab_env: &Obj) -> Environment {
    Environment::from_obj(lean_elab_environment_to_kernel_env(elab_env.clone()))
}

/// `elab_environment::add`. A checked addition may be stood in for by a valid speculative check
/// of `d` (spec 014 FR41), given the entry point's limits and cancellation token.
fn elab_add(
    elab_env: &Obj,
    d: &Obj,
    check: bool,
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: Option<&Obj>,
) -> R<Obj> {
    let kenv = {
        let k = to_kernel_env(elab_env);
        if check {
            // slean-kernel's checked addition: a valid speculative check, or the check itself (spec
            // 014 FR15).
            crate::nbe_bridge::add_checked(&k, Declaration::cast_ref(d), || {
                crate::spec::consume(&k, d, max_heartbeat, max_rec_depth, cancel_tk)
            })?
        } else {
            crate::nbe_bridge::add_unchecked(&k, Declaration::cast_ref(d), WithoutChecking(()))?
        }
    };
    Ok(lean_elab_environment_update_base_after_kernel_add(
        elab_env.clone(),
        kenv.obj().clone(),
    ))
}

/// `environment(env).add(declaration(decl, true), check)` under the entry point's scopes.
fn add_decl(
    env: Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: &Obj,
    opt_cancel_tk: &Obj,
    check: bool,
) -> Obj {
    let scopes = check.then(|| Scopes::new(max_heartbeat, max_rec_depth, cancel_tk(opt_cancel_tk)));
    let r = {
        let e = Environment::from_obj(env);
        let d = Declaration::cast_ref(decl).clone();
        let r = if check {
            crate::nbe_bridge::add_checked(&e, &d, || None)
        } else {
            crate::nbe_bridge::add_unchecked(&e, &d, WithoutChecking(()))
        }
        .map(Environment::into_obj);
        drop(d);
        drop(e);
        r
    };
    let r = catch(r);
    drop(scopes);
    r
}

/// `elab_environment(env).add(declaration(decl, true), check)` under the entry point's scopes.
fn elab_add_decl(
    env: Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: &Obj,
    opt_cancel_tk: &Obj,
    check: bool,
) -> Obj {
    let scopes = check.then(|| Scopes::new(max_heartbeat, max_rec_depth, cancel_tk(opt_cancel_tk)));
    let r = {
        let e = env;
        let d = decl.clone();
        let r = elab_add(
            &e,
            &d,
            check,
            max_heartbeat,
            max_rec_depth,
            cancel_tk(opt_cancel_tk),
        );
        drop(d);
        drop(e);
        r
    };
    let r = catch(r);
    drop(scopes);
    r
}

/// `addDeclCore (env : Kernel.Environment) (maxHeartbeat : USize) (maxRecDepth : USize)
/// (decl : @& Declaration) (cancelTk? : @& Option IO.CancelToken) : Except Kernel.Exception
/// Kernel.Environment`.
pub fn add_decl_checked(
    env: Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: &Obj,
    opt_cancel_tk: &Obj,
) -> Obj {
    crate::initialize();
    add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true)
}

/// `addDeclWithoutChecking (env : Kernel.Environment) (decl : @& Declaration)`.
pub fn add_decl_without_checking(env: Obj, decl: &Obj) -> Obj {
    crate::initialize();
    add_decl(env, 0, 0, decl, &Obj::boxed(0), false)
}

/// `Environment.addDeclCore` on an elaboration environment.
pub(crate) fn elab_add_decl_checked(
    env: Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: &Obj,
    opt_cancel_tk: &Obj,
) -> Obj {
    crate::initialize();
    elab_add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true)
}

/// `Environment.addDeclWithoutChecking` on an elaboration environment.
pub(crate) fn elab_add_decl_without_checking(env: Obj, decl: &Obj) -> Obj {
    crate::initialize();
    elab_add_decl(env, 0, 0, decl, &Obj::boxed(0), false)
}

/// spec 014 FR29: the answer to a query (`q` of `args` in `lctx`), slean-kernel's
/// ([`nbe_bridge::kernel_query`]): its value, Lean's exception, or an exception saying it could
/// not answer, which no query of Lean's tests or library meets (the census, spec 014 FR15).
fn answer(elab_env: &Obj, lctx: &Obj, q: Query, args: &[&Expr]) -> Obj {
    let kenv = to_kernel_env(elab_env);
    match crate::nbe_bridge::kernel_query(&kenv, lctx, q, args) {
        Ok(Ok(v)) => except_ok(&v),
        // spec 014 FR31: Lean's exception, as Lean's kernel raises it.
        Ok(Err(ex)) => ex.into_except(),
        Err(why) => {
            crate::nbe_bridge::census(|| (q.label().into(), format!("declined: {why}")));
            crate::exception::other(
                &kenv,
                &format!(
                    "slean: unsupported: slean-kernel cannot answer {} ({why})",
                    q.label()
                ),
            )
            .into_except()
        }
    }
}

/// `Kernel.isDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Except
/// Kernel.Exception Bool` (all arguments owned).
pub(crate) fn kernel_is_def_eq(obj_env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj {
    crate::initialize();
    answer(
        &obj_env,
        &lctx,
        Query::IsDefEq,
        &[Expr::cast_ref(&a), Expr::cast_ref(&b)],
    )
}

/// `Kernel.whnf (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception
/// Expr` (all arguments owned).
pub(crate) fn kernel_whnf(obj_env: Obj, lctx: Obj, a: Obj) -> Obj {
    crate::initialize();
    answer(&obj_env, &lctx, Query::Whnf, &[Expr::cast_ref(&a)])
}

/// `Kernel.check (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception
/// Expr` (all arguments owned).
pub(crate) fn kernel_check(obj_env: Obj, lctx: Obj, a: Obj) -> Obj {
    crate::initialize();
    answer(&obj_env, &lctx, Query::Check, &[Expr::cast_ref(&a)])
}

/// `mkCasesOnImp (env : Kernel.Environment) (declName : @& Name) : Except Kernel.Exception
/// Declaration` (`library/constructions/cases_on.cpp`).
pub(crate) fn mk_cases_on(env: Obj, n: &Obj) -> Obj {
    crate::initialize();
    let env = Environment::from_obj(env);
    // `name(n, true)`.
    let n = lean_types::init::prelude::Name::cast_ref(n).clone();
    catch(crate::cases_on::mk_cases_on(&env, &n).map(Declaration::into_obj))
}

/// `getBelieverTrustLevel (_ : Unit) : UInt32`.
pub(crate) fn believer_trust_level(_u: Obj) -> u32 {
    BELIEVER_TRUST_LEVEL
}
