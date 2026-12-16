//! The kernel entry points the elaborator calls (`kernel/environment.cpp`'s `lean_add_decl*`
//! and `library/elab_environment.cpp`'s `lean_elab_add_decl*`, `lean_kernel_*` of Lean
//! v4.36.0), replacing the C++ originals; export!'s native form makes their C entries over safe
//! functions (spec 003 DEC-4).

use crate::declaration::DefinitionSafety;
use crate::environment::Environment;
use crate::exception::{R, except_ok};
use crate::interrupt::Scopes;
use crate::local_ctx::LocalCtx;
use crate::nbe_bridge::Query;
use crate::obj::Obj;
use crate::obj::ObjExt as _;
use crate::type_checker::TypeChecker;

lean_obj::import! {
    fn lean_elab_environment_to_kernel_env(env: Obj) -> Obj = "lean_elab_environment_to_kernel_env";
}

slean_version::if_ge_4_36! {
    lean_obj::import! {
        fn lean_elab_environment_update_base_after_kernel_add(env: Obj, kenv: Obj) -> Obj =
            "lean_elab_environment_update_base_after_kernel_add";
    }
}
slean_version::if_lt_4_36! {
    lean_obj::import! {
        // In Lean <= v4.35, `updateBaseAfterKernelAdd` takes an owned 3rd argument (`decl : Declaration`).
        fn lean_elab_environment_update_base_after_kernel_add_v435(
            env: Obj,
            kenv: Obj,
            decl: Obj,
        ) -> Obj = "lean_elab_environment_update_base_after_kernel_add";
    }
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

/// `catch_kernel_exceptions`: `Except.ok r` or `Except.error ex`.
fn catch(r: R<Obj>) -> Obj {
    match r {
        Ok(a) => except_ok(&a),
        Err(e) => e.into_except(),
    }
}

/// The token of an `Option IO.CancelToken`.
fn cancel_tk(opt: &Obj) -> Option<&Obj> {
    (!opt.is_scalar()).then(|| opt.field(0))
}

/// `elab_environment::to_kernel_env`.
fn to_kernel_env(elab_env: &Obj) -> Environment {
    Environment::from_obj(lean_elab_environment_to_kernel_env(elab_env.clone()))
}

/// `elab_environment::add`. A checked addition may be stood in for by a valid speculative check
/// of `d` (spec 013 FR9), given the entry point's limits and cancellation token.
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
            // The reference's checked addition: a valid speculative check, or the check itself;
            // with the fast kernel as `SLEAN_KERNEL` and `SLEAN_DEBUG=fast-kernel-check` say (spec 014
            // FR15).
            crate::nbe_bridge::add_checked(
                &k,
                d,
                || crate::spec::consume(&k, d, max_heartbeat, max_rec_depth, cancel_tk),
                || k.add(d, true),
            )?
        } else {
            crate::nbe_bridge::add_unchecked(&k, d)?
        }
    };
    Ok(slean_version::if_else_ge_4_36!({
        lean_elab_environment_update_base_after_kernel_add(elab_env.clone(), kenv.obj().clone())
    } else {
        lean_elab_environment_update_base_after_kernel_add_v435(
            elab_env.clone(),
            kenv.obj().clone(),
            d.clone(),
        )
    }))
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
        let d = decl.clone();
        let r = if check {
            crate::nbe_bridge::add_checked(&e, &d, || None, || e.add(&d, true))
        } else {
            crate::nbe_bridge::add_unchecked(&e, &d)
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
pub fn elab_add_decl_checked(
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
pub fn elab_add_decl_without_checking(env: Obj, decl: &Obj) -> Obj {
    crate::initialize();
    elab_add_decl(env, 0, 0, decl, &Obj::boxed(0), false)
}

/// `type_checker(env.to_kernel_env(), local_ctx(lctx))` running `f`; the elaboration
/// environment, the kernel environment and the context stay alive until `f` returns, as the
/// C++ temporaries do.
fn with_type_checker(env: Obj, lctx: Obj, f: impl FnOnce(&mut TypeChecker) -> R<Obj>) -> Obj {
    let r = {
        let kenv = to_kernel_env(&env);
        let l = LocalCtx::from_obj(lctx);
        let mut tc = TypeChecker::new(&kenv, &l, None, DefinitionSafety::Safe);
        f(&mut tc)
    };
    let r = catch(r);
    drop(env);
    r
}

/// spec 014 FR29: slean-kernel's answer to a query, if it gives one ([`nbe_bridge::kernel_query`]).
fn fast_query(
    elab_env: &Obj,
    lctx: &Obj,
    q: Query,
    args: &[&Obj],
) -> Result<Result<Obj, Box<crate::exception::KernelError>>, String> {
    let kenv = to_kernel_env(elab_env);
    crate::nbe_bridge::kernel_query(&kenv, lctx, q, args)
}

/// The answer to a query: slean-kernel's `fast` with the fast kernel deciding; the reference's
/// otherwise (with `SLEAN_DEBUG=fast-kernel-check`, held against slean-kernel's).
fn answer(
    q: Query,
    fast: Result<Result<Obj, Box<crate::exception::KernelError>>, String>,
    reference: impl FnOnce() -> Obj,
) -> Obj {
    let why = match crate::nbe_bridge::mode() {
        crate::nbe_bridge::Mode::Nbe => match fast {
            Ok(Ok(v)) => return except_ok(&v),
            // spec 014 FR31: Lean's exception, as the reference raises it.
            Ok(Err(ex)) => return ex.into_except(),
            Err(why) => why,
        },
        crate::nbe_bridge::Mode::Shadow => {
            let r = reference();
            crate::nbe_bridge::compare_query(q, fast.ok(), &r);
            return r;
        }
        crate::nbe_bridge::Mode::Off => "the reference kernel alone".into(),
    };
    crate::nbe_bridge::census(|| (q.label().into(), why));
    reference()
}

/// `Kernel.isDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Except
/// Kernel.Exception Bool` (all arguments owned).
pub fn kernel_is_def_eq(obj_env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj {
    crate::initialize();
    let fast = fast_query(&obj_env, &lctx, Query::IsDefEq, &[&a, &b]);
    answer(Query::IsDefEq, fast, || {
        with_type_checker(obj_env, lctx, move |tc| {
            tc.is_def_eq(&a, &b).map(|v| Obj::boxed(usize::from(v)))
        })
    })
}

/// `Kernel.whnf (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception
/// Expr` (all arguments owned).
pub fn kernel_whnf(obj_env: Obj, lctx: Obj, a: Obj) -> Obj {
    crate::initialize();
    let fast = fast_query(&obj_env, &lctx, Query::Whnf, &[&a]);
    answer(Query::Whnf, fast, || {
        with_type_checker(obj_env, lctx, move |tc| tc.whnf(&a))
    })
}

/// `Kernel.check (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception
/// Expr` (all arguments owned).
pub fn kernel_check(obj_env: Obj, lctx: Obj, a: Obj) -> Obj {
    crate::initialize();
    let fast = fast_query(&obj_env, &lctx, Query::Check, &[&a]);
    answer(Query::Check, fast, || {
        with_type_checker(obj_env, lctx, move |tc| {
            tc.check_ignore_undefined_universes(&a)
        })
    })
}

/// `mkCasesOnImp (env : Kernel.Environment) (declName : @& Name) : Except Kernel.Exception
/// Declaration` (`library/constructions/cases_on.cpp`).
pub fn mk_cases_on(env: Obj, n: &Obj) -> Obj {
    crate::initialize();
    crate::nbe_bridge::census(|| ("mkCasesOn".into(), "entry".into()));
    let env = Environment::from_obj(env);
    // `name(n, true)`.
    let n = n.clone();
    catch(crate::cases_on::mk_cases_on(&env, &n))
}

/// `getBelieverTrustLevel (_ : Unit) : UInt32`.
pub fn believer_trust_level(_u: Obj) -> u32 {
    BELIEVER_TRUST_LEVEL
}
