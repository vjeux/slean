//! Lean/Namespace.lean: the namespace queries over `namespacesExt` (`isNamespace`, `getNamespaces`,
//! and `registerNamespace`'s check, its entry added by Lean's code).

use lean_containers::SMapExt;
use lean_obj::{LeanLazy, Obj, Value};
use lean_types::init::data::iterators::basic::Iter;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi, Visibility,
};
use lean_types::{Boxed, BoxedApi, Prod};

type State = SMap<Name, Boxed<Visibility>>;

lean_obj::import! {
    /// `SMap.iter s` as `getNamespaces` specializes it (`s.map₁.iter.append s.map₂.iter`: the
    /// hash map's buckets, then the persistent map's trie), compiler-made
    /// (`Lean.SMap.iter._at_.Lean.Environment.getNamespaces.spec_0._redArg`; spec 016 FR53 generates
    /// it from its IR where no compiled original is linked).
    fn smap_iter(s: State) -> Iter<Obj, Prod<Name, Boxed<Visibility>>> = "l_Lean_SMap_iter___at___00Lean_Environment_getNamespaces_spec__0___redArg";
}

/// `{}`: the state's `Inhabited` default.
static STATE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| State::empty().into_obj());

fn with_state<R>(env: &LeanEnvironment, f: impl FnOnce(&State) -> R) -> R {
    let ext: &PersistentEnvExtension<Name, Name, State> =
        lean_calls::lean::namespace::NAMESPACES_EXT.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj());
    let mode = ext.to_env_extension().async_mode().clone();
    let s = crate::environment::persistent_state_ref(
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
    with_state(env, |s| s.contains(n))
}

/// `Environment.getNamespaces env`: an iterator over every namespace of `env`,
/// `namespacesExt.getState env |>.iter.map (·.1)` (the state's `SMap.iter`, whose pairs `map`
/// projects to their names without a state of its own, so the iterator is the `SMap`'s).
pub fn get_namespaces(env: LeanEnvironment) -> Iter<Obj, Name> {
    let it = smap_iter(with_state(&env, |s| s.clone()));
    Iter::from_obj(it.into_obj())
}

/// `Environment.registerNamespace env n`: unchanged when `n` is already a public namespace, else
/// `namespacesExt.addEntry env n` (the extension's mode, the unlogged-write check, no declaration).
pub fn register_namespace(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    let public = with_state(&env, |s| {
        s.find(&n).is_some_and(|v| v.get() == Visibility::Public)
    });
    if public {
        return env;
    }
    let ext: &PersistentEnvExtension<Name, Name, State> =
        lean_calls::lean::namespace::NAMESPACES_EXT.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.as_obj()).clone();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::environment::add_entry(
        ext,
        env,
        n.into_obj(),
        &mode,
        Name::anonymous(),
        <lean_types::lean::environment::WriteLog as lean_types::lean::environment::WriteLogApi>::missing(),
    )
}
