//! Environment extension access shared by the ports: `EnvExtension.getState`/`modifyState` and
//! `ScopedEnvExtension.getState`/`modifyState`, through their ports on
//! the extensions' global objects.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtension, EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi,
};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};

/// `ext.getState env` for an `EnvExtension σ` (its own async mode, `asyncDecl := .anonymous`,
/// `genRecorded := false`).
pub fn env_ext_get_state<S: Value>(
    inst: &Inhabited<S>,
    ext: &EnvExtension<S>,
    env: LeanEnvironment,
) -> S {
    let mode = ext.async_mode().clone();
    crate::env::typed::env_ext_get_state_unsafe(inst, ext, env, &mode, anonymous(), false)
}

/// `ext.modifyState env f` for an `EnvExtension σ` (its own async mode, `bumpGen := true`,
/// `log := .missing`): `f` gets the Lean values it uses as `captures` (the closure's own fixed
/// arguments, spec 003 FR13).
pub fn env_ext_modify_state<S: Value>(
    ext: &EnvExtension<S>,
    env: LeanEnvironment,
    captures: Vec<Obj>,
    f: fn(&[Obj], S) -> S,
) -> LeanEnvironment {
    let mode = ext.async_mode().clone();
    let f = Closure::from_fn_with(captures, 1, move |caps, mut args| {
        f(caps, S::from_obj(args.pop().expect("one argument"))).into_obj()
    });
    crate::env::environment::env_ext_modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext.clone())),
        env,
        f.into_obj(),
        &mode,
        anonymous(),
        true,
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// The scoped extension `obj` is (a `builtin_initialize` global).
pub fn scoped_ext<A: Value, B: Value, S: Value>(
    obj: &lean_obj::Obj,
) -> ScopedEnvExtension<A, B, S> {
    ScopedEnvExtension::from_obj(obj.clone())
}

/// `ext.getState env` for a `ScopedEnvExtension α β σ` (its async mode, `genRecorded := false`).
pub fn scoped_get_state<A: Value, B: Value, S: Value>(
    inst: &Inhabited<S>,
    ext: &ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
) -> S {
    let mode = ext.ext().to_env_extension().async_mode().clone();
    crate::env::typed::scoped_ext_get_state(inst, ext, env, &mode, false)
}

/// `ext.modifyState env f` for a `ScopedEnvExtension α β σ`, `f` over its `captures` as
/// [`env_ext_modify_state`]'s.
pub fn scoped_modify_state<A: Value, B: Value, S: Value>(
    ext: &ScopedEnvExtension<A, B, S>,
    env: LeanEnvironment,
    captures: Vec<Obj>,
    f: fn(&[Obj], S) -> S,
) -> LeanEnvironment {
    let f = Closure::from_fn_with(captures, 1, move |caps, mut args| {
        f(caps, S::from_obj(args.pop().expect("one argument"))).into_obj()
    });
    crate::env::scoped_env_extension::modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext.clone())),
        env,
        f.into_obj(),
    )
}

/// `Name.anonymous`.
pub fn anonymous() -> Name {
    Name::from_obj(lean_obj::Obj::boxed(0))
}
