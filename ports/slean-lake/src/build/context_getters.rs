//! Lake.Build.Context's monad-generic getters (`Lake/Build/Context.lean`): each maps a
//! projection over `getBuildContext` (the `MonadBuild` instance's `read`) with the `Functor`
//! instance's `map`, nested as the original composes them.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor").field(i)
}

/// `f <$> x` with a `Functor` instance (`[map, mapConst]`).
fn map(functor: &Obj, f: Obj, x: Obj) -> Obj {
    Closure::cast_ref(field(functor, 0)).apply(vec![Obj::boxed(0), Obj::boxed(0), f, x])
}

fn proj(i: usize) -> Obj {
    Closure::from_fn(1, move |args| field(&args[0], i).clone()).into_obj()
}

/// A `BuildConfig` byte, boxed (`oldMode` 0, `trustHash` 1, `noBuild` 2, `verbosity` 4).
fn byte(i: usize) -> Obj {
    Closure::from_fn(1, move |args| {
        Obj::boxed(usize::from(args[0].ctor().expect("a BuildConfig").u8(i)))
    })
    .into_obj()
}

/// `(· == v) <$>` on a boxed `Verbosity`.
fn verbosity_is(v: usize) -> Obj {
    Closure::from_fn(1, move |args| {
        Obj::boxed(usize::from(args[0].unbox() == Some(v)))
    })
    .into_obj()
}

/// `Lake.getBuildContext` (`readThe BuildContext`): the instance's `read` itself.
#[lean_obj::lean_export("Lake.getBuildContext._redArg", boxed)]
#[lean_obj::lean_export("Lake.getBuildContext", erased = [0], boxed)]
pub fn get_build_context(inst: &Obj) -> Obj {
    inst.clone()
}

/// `Lake.getLeanTrace`.
#[lean_obj::lean_export("Lake.getLeanTrace._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getLeanTrace", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_lean_trace(functor: impl Value, inst: Obj) -> Obj {
    map(functor.as_obj(), proj(2), inst)
}

/// `Lake.getBuildConfig`.
#[lean_obj::lean_export("Lake.getBuildConfig._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getBuildConfig", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_build_config(functor: impl Value, inst: Obj) -> Obj {
    map(functor.as_obj(), proj(0), inst)
}

fn config_map(functor: impl Value, inst: Obj, f: Obj) -> Obj {
    let cfg = map(functor.as_obj(), proj(0), inst);
    map(functor.as_obj(), f, cfg)
}

/// `Lake.getIsOldMode`.
#[lean_obj::lean_export("Lake.getIsOldMode._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getIsOldMode", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_is_old_mode(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, byte(0))
}

/// `Lake.getTrustHash`.
#[lean_obj::lean_export("Lake.getTrustHash._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getTrustHash", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_trust_hash(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, byte(1))
}

/// `Lake.getNoBuild`.
#[lean_obj::lean_export("Lake.getNoBuild._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getNoBuild", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_no_build(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, byte(2))
}

/// `Lake.getVerbosity`.
#[lean_obj::lean_export("Lake.getVerbosity._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getVerbosity", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_verbosity(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, byte(4))
}

/// `Lake.getIsVerbose`.
#[lean_obj::lean_export("Lake.getIsVerbose._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getIsVerbose", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_is_verbose(functor: impl Value, inst: Obj) -> Obj {
    let v = get_verbosity(functor.as_obj().clone(), inst);
    map(functor.as_obj(), verbosity_is(2), v)
}

/// `Lake.getIsQuiet`.
#[lean_obj::lean_export("Lake.getIsQuiet._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getIsQuiet", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_is_quiet(functor: impl Value, inst: Obj) -> Obj {
    let v = get_verbosity(functor.as_obj().clone(), inst);
    map(functor.as_obj(), verbosity_is(0), v)
}

/// `Lake.getLeanOptOverrides`.
#[lean_obj::lean_export("Lake.getLeanOptOverrides._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getLeanOptOverrides", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_lean_opt_overrides(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, proj(3))
}

/// `Lake.getMacOSXDeploymentTarget?`.
#[lean_obj::lean_export("Lake.getMacOSXDeploymentTarget?._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getMacOSXDeploymentTarget?", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_macosx_deployment_target_q(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, proj(4))
}

/// `Lake.getMaxRevs` (new in v4.37): the build configuration's `maxRevs`, its sixth object field.
#[lean_obj::lean_export("Lake.getMaxRevs._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.getMaxRevs", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_max_revs(functor: impl Value, inst: Obj) -> Obj {
    config_map(functor, inst, proj(5))
}

/// `Lake.instMonadLiftLakeMBuildTOfPure` (`[Pure m]`, the `pure` closure): `monadLift x` reads
/// the build context and runs the `LakeM` action on its `Lake.Context` (field 1), returning
/// its result through `pure`.
#[lean_obj::lean_export(
    "Lake.instMonadLiftLakeMBuildTOfPure._redArg",
    types(x0 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.instMonadLiftLakeMBuildTOfPure", erased = [0], types(x1 = "lean_types::init::prelude::Pure<lean_obj::Obj>"))]
pub fn inst_monad_lift_lake_m(pure_inst: impl Value) -> Obj {
    let p = lean_obj::Shared::new(pure_inst.into_obj());
    Closure::from_fn(3, move |args| {
        let r = Closure::cast_ref(&args[1]).apply1(field(&args[2], 1).clone());
        Closure::cast_ref(p.get()).apply2(Obj::boxed(0), r)
    })
    .into_obj()
}

/// `Lake.instMonadLiftLakeMBuildTOfPure._redArg._lam_0 inst x ctx`: the lifted action's body.
#[lean_obj::lean_export("Lake.instMonadLiftLakeMBuildTOfPure._redArg._lam_0", erased = [1])]
pub fn inst_monad_lift_lake_m_lam(pure_inst: Obj, x: Obj, ctx: Obj) -> Obj {
    let r = Closure::from_obj(x).into_apply1(field(&ctx, 1).clone());
    Closure::from_obj(pure_inst).into_apply2(Obj::boxed(0), r)
}

/// `Lake.getCurrPackage?` (`read` of the `MonadReaderOf CurrPackage` instance): the instance
/// itself.
#[lean_obj::lean_export("Lake.getCurrPackage?", erased = [0], boxed, types(x1 = "&lean_types::init::prelude::MonadReaderOf<lean_obj::Obj>"))]
pub fn get_curr_package_q<T: Value>(inst: &T) -> Obj {
    inst.as_obj().clone()
}

/// `Lake.getCurrPackage?._redArg`.
#[lean_obj::lean_export("Lake.getCurrPackage?._redArg", boxed)]
pub fn get_curr_package_q_r(inst: &Obj) -> Obj {
    inst.clone()
}

/// `Lake.withCurrPackage? pkg? x`: `x` with the current package replaced (the
/// `MonadWithReaderOf` instance's `withReader`).
#[lean_obj::lean_export(
    "Lake.withCurrPackage?._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.withCurrPackage?", erased = [0, 1], types(x2 = "lean_types::init::prelude::MonadWithReader<lean_obj::Obj>", x3 = "lean_types::Option<lean_obj::Obj>"))]
pub fn with_curr_package_q(inst: impl Value, pkg_q: impl Value, x: Obj) -> Obj {
    let p = lean_obj::Shared::new(pkg_q.into_obj());
    let f = Closure::from_fn(1, move |_| p.get().clone()).into_obj();
    Closure::cast_ref(inst.as_obj()).apply(vec![Obj::boxed(0), f, x])
}

/// `Lake.withCurrPackage pkg x`: `withCurrPackage? (some pkg) x`.
#[lean_obj::lean_export("Lake.withCurrPackage._redArg", types(x0 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.withCurrPackage", erased = [0, 1], types(x2 = "lean_types::init::prelude::MonadWithReader<lean_obj::Obj>"))]
pub fn with_curr_package(inst: impl Value, pkg: Obj, x: Obj) -> Obj {
    with_curr_package_q(inst, Obj::new_ctor(1, [pkg], 0).finish(), x)
}
