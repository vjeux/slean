//! Lean/Namespace.lean: the namespace queries over `namespacesExt` (`isNamespace`, `getNamespaces`,
//! and `registerNamespace`'s check, its entry added by Lean's code).

use lean_obj::{LeanLazy, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi, Visibility,
};
use lean_types::{Boxed, BoxedApi};
use slean_rt::containers::SMapExt;

type State = SMap<Name, Boxed<Visibility>>;

/// `{}`: the state's `Inhabited` default.
static STATE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| State::empty().into_obj());

fn with_state<R>(env: &LeanEnvironment, f: impl FnOnce(&State) -> R) -> R {
    let ext: &PersistentEnvExtension<Name, Name, State> =
        crate::lean_globals::lean::namespace::NAMESPACES_EXT.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj());
    let mode = ext.to_env_extension().async_mode().clone();
    let s = crate::env::environment::persistent_state_ref(
        || STATE_DEFAULT.get().clone(),
        ext,
        env,
        &mode,
        &Name::anonymous(),
        false,
    );
    f(State::cast_ref(&s))
}

/// `Environment.isNamespace env n`.
pub fn is_namespace(env: LeanEnvironment, n: &Name) -> bool {
    is_namespace_ref(&env, n)
}
pub(crate) fn is_namespace_ref(env: &LeanEnvironment, n: &Name) -> bool {
    let is_there = with_state(env, |s| s.contains(n));
    if !is_there {
        slean_rt::containers::asked::not_shown(n);
    }
    is_there
}

/// `Environment.registerNamespace env n`: unchanged when `n` is already a public namespace, else
/// `namespacesExt.addEntry env n` (the extension's mode, the unlogged-write check, no declaration).
#[lean_obj::lean_export("Lean.Environment.registerNamespace")]
pub fn register_namespace(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    let public = with_state(&env, |s| {
        s.find(&n).is_some_and(|v| v.get() == Visibility::Public)
    });
    if public {
        return env;
    }
    slean_rt::containers::asked::not_shown(&n);
    let ext: &PersistentEnvExtension<Name, Name, State> =
        crate::lean_globals::lean::namespace::NAMESPACES_EXT.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj()).clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext,
        env,
        n.into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}
