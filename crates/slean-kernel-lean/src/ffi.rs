//! The kernel entry points the elaborator calls (`kernel/environment.cpp`'s `lean_add_decl*`
//! and `library/elab_environment.cpp`'s `lean_elab_add_decl*`, `lean_kernel_*` of Lean
//! v4.36.0), replacing the C++ originals. With `SLEAN_CROSSCHECK` set, each call also runs the
//! C++ original and aborts on any difference in the result or in the objects allocated.

use crate::declaration::DefinitionSafety;
use crate::environment::Environment;
use crate::exception::{R, except_ok};
use crate::interrupt::Scopes;
use crate::local_ctx::LocalCtx;
use crate::obj::Obj;
use crate::type_checker::TypeChecker;
use slean_leanobj::crosscheck::{self, Shape, serialize_diff};
use slean_leanobj::fx::FxHashMap;
use slean_rt::lean::*;

unsafe extern "C-unwind" {
    fn lean_elab_environment_to_kernel_env(env: *mut lean_object) -> *mut lean_object;
    fn lean_elab_environment_update_base_after_kernel_add(
        env: *mut lean_object,
        kenv: *mut lean_object,
    ) -> *mut lean_object;
}

/// `LEAN_BELIEVER_TRUST_LEVEL`.
const BELIEVER_TRUST_LEVEL: u32 = 1024;

type AddDeclFn = unsafe extern "C" fn(
    *mut lean_object,
    usize,
    usize,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
type AddDeclWithoutCheckingFn =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type KernelFn3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;
type KernelFn4 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
type TrustLevelFn = unsafe extern "C" fn(*mut lean_object) -> u32;
type MkCasesOnFn = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;

/// `catch_kernel_exceptions`: `Except.ok r` or `Except.error ex`.
fn catch(r: R<Obj>) -> *mut lean_object {
    match r {
        Ok(a) => except_ok(&a).into_raw(),
        Err(e) => e.into_except().into_raw(),
    }
}

fn cancel_tk(opt: *mut lean_object) -> *mut lean_object {
    if lean_is_scalar(opt) {
        std::ptr::null_mut()
    } else {
        unsafe { lean_ctor_get(opt, 0) }
    }
}

/// `elab_environment::to_kernel_env`.
fn to_kernel_env(elab_env: &Obj) -> Environment {
    Environment::from_obj(unsafe {
        Obj::from_owned(lean_elab_environment_to_kernel_env(elab_env.to_obj_arg()))
    })
}

/// `elab_environment::add`. A checked addition may be stood in for by a valid speculative check
/// of `d` (spec 013 FR9), given the entry point's limits and cancellation token.
fn elab_add(
    elab_env: &Obj,
    d: &Obj,
    check: bool,
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: *mut lean_object,
) -> R<Obj> {
    let kenv = {
        let k = to_kernel_env(elab_env);
        let spec = if check {
            crate::spec::consume(&k, d, max_heartbeat, max_rec_depth, cancel_tk)
        } else {
            None
        };
        match spec {
            Some(e) => e,
            None => k.add(d, check)?,
        }
    };
    Ok(unsafe {
        Obj::from_owned(lean_elab_environment_update_base_after_kernel_add(
            elab_env.to_obj_arg(),
            kenv.obj().to_obj_arg(),
        ))
    })
}

/// The cross-check's view of an `Except Kernel.Exception α` result: an `ok` value by its
/// differences from `ok_old`, an exception by its fields, the environment it holds by its
/// differences from `env_old` (the input kernel environment, which every exception holds).
unsafe fn except_shape(
    r: *mut lean_object,
    ok_old: *mut lean_object,
    env_old: *mut lean_object,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
) {
    unsafe {
        let tag = lean_ptr_tag(r);
        out.push(u64::from(tag));
        let v = lean_ctor_get(r, 0);
        if tag == 1 {
            serialize_diff(v, ok_old, out, ids);
        } else if lean_is_scalar(v) {
            out.extend([0, v as u64]);
        } else {
            let n = lean_ctor_num_objs(v);
            out.extend([u64::from(lean_ptr_tag(v)), u64::from(n)]);
            for i in 0..n {
                let old = if i == 0 {
                    env_old
                } else {
                    std::ptr::null_mut()
                };
                serialize_diff(lean_ctor_get(v, i), old, out, ids);
            }
        }
    }
}

/// [`except_shape`] for a result computed from an elaboration environment.
unsafe fn elab_except_shape(
    r: *mut lean_object,
    ok_old: *mut lean_object,
    elab_env: *mut lean_object,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
) {
    unsafe {
        lean_inc(elab_env);
        let kenv = lean_elab_environment_to_kernel_env(elab_env);
        except_shape(r, ok_old, kenv, out, ids);
        lean_dec(kenv);
    }
}

/// Runs `rust` (the port), cross-checked against the C++ original `cpp` when enabled. Each run
/// gets its own references to the `owned` arguments, so no run sees them exclusive (and none
/// updates them in place); the caller's references are released afterwards.
fn cross_checked(
    symbol: &str,
    owned: &[*mut lean_object],
    shape: &dyn Fn(*mut lean_object, &mut Vec<u64>, &mut FxHashMap<usize, u64>),
    rust: impl FnOnce() -> *mut lean_object,
    cpp: impl Fn() -> Option<*mut lean_object>,
) -> *mut lean_object {
    let inc_all = || {
        for &o in owned {
            unsafe { lean_inc(o) };
        }
    };
    let r = crosscheck::object_call_with(
        symbol,
        Shape::Custom(shape),
        || {
            inc_all();
            rust()
        },
        || {
            inc_all();
            let r = cpp();
            if r.is_none() {
                for &o in owned {
                    unsafe { lean_dec(o) };
                }
            }
            r
        },
    );
    for &o in owned {
        unsafe { lean_dec(o) };
    }
    r
}

/// Cross-checking: sets the C++ kernel's heartbeat counter (`interrupt.cpp`'s thread-local
/// `g_heartbeat`, which the C++ runs share with nothing else) to the count this port starts the
/// call from, so both reach a deterministic timeout at the same point.
fn sync_cpp_heartbeat(opt_cancel_tk: *mut lean_object) {
    unsafe extern "C" {
        fn dlsym(
            handle: *mut std::ffi::c_void,
            symbol: *const std::ffi::c_char,
        ) -> *mut std::ffi::c_void;
    }
    fn cpp_fn(name: &std::ffi::CStr) -> unsafe extern "C" fn() {
        // SAFETY: RTLD_DEFAULT (null) searches the executable, which is linked with -rdynamic.
        let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
        if p.is_null() {
            eprintln!("slean: SLEAN_CROSSCHECK: this binary has no {name:?}");
            std::process::abort();
        }
        // SAFETY: `lean::reset_heartbeat` and `lean::inc_heartbeat` are `void ()`.
        unsafe { std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C" fn()>(p) }
    }
    let n = crate::interrupt::entry_heartbeat(cancel_tk(opt_cancel_tk));
    let reset = cpp_fn(c"_ZN4lean15reset_heartbeatEv");
    let inc = cpp_fn(c"_ZN4lean13inc_heartbeatEv");
    unsafe {
        reset();
        for _ in 0..n {
            inc();
        }
    }
}

/// `environment(env).add(declaration(decl, true), check)` under the entry point's scopes.
unsafe fn add_decl(
    env: *mut lean_object,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: *mut lean_object,
    opt_cancel_tk: *mut lean_object,
    check: bool,
) -> *mut lean_object {
    let scopes = check.then(|| Scopes::new(max_heartbeat, max_rec_depth, cancel_tk(opt_cancel_tk)));
    let r = {
        let e = Environment::from_obj(unsafe { Obj::from_owned(env) });
        let d = unsafe { Obj::from_borrowed(decl) };
        let r = e.add(&d, check).map(Environment::into_obj);
        drop(d);
        drop(e);
        r
    };
    let r = catch(r);
    drop(scopes);
    r
}

/// `elab_environment(env).add(declaration(decl, true), check)` under the entry point's scopes.
unsafe fn elab_add_decl(
    env: *mut lean_object,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: *mut lean_object,
    opt_cancel_tk: *mut lean_object,
    check: bool,
) -> *mut lean_object {
    let scopes = check.then(|| Scopes::new(max_heartbeat, max_rec_depth, cancel_tk(opt_cancel_tk)));
    let r = {
        let e = unsafe { Obj::from_owned(env) };
        let d = unsafe { Obj::from_borrowed(decl) };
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
/// (decl : @& Declaration) (cancelTk? : @& Option IO.CancelToken) : Except Kernel.Exception Kernel.Environment`.
///
/// # Safety
/// Lean's calling convention for this signature.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_add_decl(
    env: *mut lean_object,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: *mut lean_object,
    opt_cancel_tk: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true) };
    }
    cross_checked(
        "lean_add_decl",
        &[env],
        &|r, out, ids| unsafe { except_shape(r, env, env, out, ids) },
        || unsafe { add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true) },
        || unsafe {
            crosscheck::original::<AddDeclFn>("lean_add_decl").map(|f| {
                sync_cpp_heartbeat(opt_cancel_tk);
                f(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk)
            })
        },
    )
}

/// `addDeclWithoutChecking (env : Kernel.Environment) (decl : @& Declaration)`.
///
/// # Safety
/// Lean's calling convention for this signature.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_add_decl_without_checking(
    env: *mut lean_object,
    decl: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { add_decl(env, 0, 0, decl, lean_box(0), false) };
    }
    cross_checked(
        "lean_add_decl_without_checking",
        &[env],
        &|r, out, ids| unsafe { except_shape(r, env, env, out, ids) },
        || unsafe { add_decl(env, 0, 0, decl, lean_box(0), false) },
        || unsafe {
            crosscheck::original::<AddDeclWithoutCheckingFn>("lean_add_decl_without_checking")
                .map(|f| f(env, decl))
        },
    )
}

/// `Environment.addDeclCore` on an elaboration environment.
///
/// # Safety
/// Lean's calling convention for this signature.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_elab_add_decl(
    env: *mut lean_object,
    max_heartbeat: usize,
    max_rec_depth: usize,
    decl: *mut lean_object,
    opt_cancel_tk: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe {
            elab_add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true)
        };
    }
    cross_checked(
        "lean_elab_add_decl",
        &[env],
        &|r, out, ids| unsafe { elab_except_shape(r, env, env, out, ids) },
        || unsafe { elab_add_decl(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk, true) },
        || unsafe {
            crosscheck::original::<AddDeclFn>("lean_elab_add_decl").map(|f| {
                sync_cpp_heartbeat(opt_cancel_tk);
                f(env, max_heartbeat, max_rec_depth, decl, opt_cancel_tk)
            })
        },
    )
}

/// `Environment.addDeclWithoutChecking` on an elaboration environment.
///
/// # Safety
/// Lean's calling convention for this signature.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_elab_add_decl_without_checking(
    env: *mut lean_object,
    decl: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { elab_add_decl(env, 0, 0, decl, lean_box(0), false) };
    }
    cross_checked(
        "lean_elab_add_decl_without_checking",
        &[env],
        &|r, out, ids| unsafe { elab_except_shape(r, env, env, out, ids) },
        || unsafe { elab_add_decl(env, 0, 0, decl, lean_box(0), false) },
        || unsafe {
            crosscheck::original::<AddDeclWithoutCheckingFn>("lean_elab_add_decl_without_checking")
                .map(|f| f(env, decl))
        },
    )
}

/// `type_checker(env.to_kernel_env(), local_ctx(lctx))` running `f`; the elaboration
/// environment, the kernel environment and the context stay alive until `f` returns, as the
/// C++ temporaries do.
unsafe fn with_type_checker(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    f: impl FnOnce(&mut TypeChecker) -> R<Obj>,
) -> *mut lean_object {
    let env = unsafe { Obj::from_owned(obj_env) };
    let r = {
        let kenv = to_kernel_env(&env);
        let l = LocalCtx::from_obj(unsafe { Obj::from_owned(lctx) });
        let mut tc = TypeChecker::new(&kenv, &l, None, DefinitionSafety::Safe);
        f(&mut tc)
    };
    let r = catch(r);
    drop(env);
    r
}

unsafe fn kernel_is_def_eq(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        with_type_checker(obj_env, lctx, |tc| {
            let (a, b) = (Obj::from_owned(a), Obj::from_owned(b));
            tc.is_def_eq(&a, &b).map(|v| Obj::boxed(usize::from(v)))
        })
    }
}

unsafe fn kernel_whnf(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        with_type_checker(obj_env, lctx, |tc| {
            let a = Obj::from_owned(a);
            tc.whnf(&a)
        })
    }
}

unsafe fn kernel_check(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        with_type_checker(obj_env, lctx, |tc| {
            let a = Obj::from_owned(a);
            tc.check_ignore_undefined_universes(&a)
        })
    }
}

/// `Kernel.isDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Except Kernel.Exception Bool`.
///
/// # Safety
/// Lean's calling convention (all arguments owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_is_def_eq(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { kernel_is_def_eq(obj_env, lctx, a, b) };
    }
    cross_checked(
        "lean_kernel_is_def_eq",
        &[obj_env, lctx, a, b],
        &|r, out, ids| unsafe { elab_except_shape(r, std::ptr::null_mut(), obj_env, out, ids) },
        || unsafe { kernel_is_def_eq(obj_env, lctx, a, b) },
        || unsafe {
            crosscheck::original::<KernelFn4>("lean_kernel_is_def_eq")
                .map(|f| f(obj_env, lctx, a, b))
        },
    )
}

/// `Kernel.whnf (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr`.
///
/// # Safety
/// Lean's calling convention (all arguments owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_whnf(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { kernel_whnf(obj_env, lctx, a) };
    }
    cross_checked(
        "lean_kernel_whnf",
        &[obj_env, lctx, a],
        &|r, out, ids| unsafe { elab_except_shape(r, std::ptr::null_mut(), obj_env, out, ids) },
        || unsafe { kernel_whnf(obj_env, lctx, a) },
        || unsafe {
            crosscheck::original::<KernelFn3>("lean_kernel_whnf").map(|f| f(obj_env, lctx, a))
        },
    )
}

/// `Kernel.check (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr`.
///
/// # Safety
/// Lean's calling convention (all arguments owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_kernel_check(
    obj_env: *mut lean_object,
    lctx: *mut lean_object,
    a: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    if !crosscheck::enabled() {
        return unsafe { kernel_check(obj_env, lctx, a) };
    }
    cross_checked(
        "lean_kernel_check",
        &[obj_env, lctx, a],
        &|r, out, ids| unsafe { elab_except_shape(r, std::ptr::null_mut(), obj_env, out, ids) },
        || unsafe { kernel_check(obj_env, lctx, a) },
        || unsafe {
            crosscheck::original::<KernelFn3>("lean_kernel_check").map(|f| f(obj_env, lctx, a))
        },
    )
}

/// `mkCasesOnImp (env : Kernel.Environment) (declName : @& Name) : Except Kernel.Exception
/// Declaration` (`library/constructions/cases_on.cpp`).
///
/// # Safety
/// Lean's calling convention for this signature: `env` owned, `n` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_cases_on(
    env: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    crate::initialize();
    let rust = || unsafe {
        let env = Environment::from_obj(Obj::from_owned(env));
        // `name(n, true)`.
        let n = Obj::from_borrowed(n);
        catch(crate::cases_on::mk_cases_on(&env, &n))
    };
    if !crosscheck::enabled() {
        return rust();
    }
    cross_checked(
        "lean_mk_cases_on",
        &[env],
        &|r, out, ids| unsafe { except_shape(r, std::ptr::null_mut(), env, out, ids) },
        rust,
        || unsafe { crosscheck::original::<MkCasesOnFn>("lean_mk_cases_on").map(|f| f(env, n)) },
    )
}

/// `getBelieverTrustLevel (_ : Unit) : UInt32`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_believer_trust_level(u: *mut lean_object) -> u32 {
    crosscheck::scalar_call(
        "lean_internal_get_believer_trust_level",
        || BELIEVER_TRUST_LEVEL,
        || unsafe {
            crosscheck::original::<TrustLevelFn>("lean_internal_get_believer_trust_level")
                .map(|f| f(u))
        },
    )
}
