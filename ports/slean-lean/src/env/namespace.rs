//! Lean/Namespace.lean: the namespace queries over `namespacesExt` (`isNamespace`, `getNamespaces`,
//! and `registerNamespace`'s check, its entry added by Lean's code).

use lean_obj::{LeanLazy, Nat, Obj, Value};
use lean_types::init::data::iterators::basic::Iter;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, PersistentEnvExtension, PersistentEnvExtensionApi, Visibility,
};
use lean_types::{Boxed, BoxedApi};
use slean_rt::containers::SMapExt;

type State = SMap<Name, Boxed<Visibility>>;

/// `SMap.iter s` (Lean/Data/SMap.lean) as `getNamespaces` specializes it
/// (`Lean.SMap.iter._at_.Lean.Environment.getNamespaces.spec_0._redArg`):
/// `s.map₁.iter.append s.map₂.iter`, laid out as the compiled specialization builds it. The
/// hash map (`Raw`: size, buckets) iterates its buckets' association lists, a `Flatten` over
/// the buckets' `ArrayIterator` (array, position 0) with no inner iterator yet; the persistent
/// map (its root node) iterates through the zipper `Zipper.prependNode root .done`; `append`
/// starts in its first iterator (`Append.fst`). `IterM`, `Iter` and `Map`'s state are their one
/// field.
fn smap_iter(s: &State) -> Obj {
    let c = s.as_obj().ctor().expect("an SMap");
    let (map1, map2) = (c.field(0), c.field(1));
    let buckets = map1.ctor().expect("a HashMap").field(1).clone();
    let buckets_it = Obj::new_ctor(0, [buckets, Nat::small(0).into_obj()], 0).finish();
    let flatten = Obj::new_ctor(0, [buckets_it, Obj::boxed(0)], 0).finish();
    let zipper = crate::data::data::persistent_hash_map_iter::prepend_node(
        lean_types::lean::data::persistent_hash_map::Node::from_obj(map2.clone()),
        lean_types::lean::data::iterators::producers::persistent_hash_map::Zipper::from_obj(
            Obj::boxed(0),
        ),
    );
    Obj::new_ctor(0, [flatten, zipper], 0).finish()
}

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
#[lean_obj::lean_export("Lean.Environment.isNamespace", boxed)]
pub fn is_namespace(env: LeanEnvironment, n: &Name) -> bool {
    is_namespace_ref(&env, n)
}
pub(crate) fn is_namespace_ref(env: &LeanEnvironment, n: &Name) -> bool {
    with_state(env, |s| s.contains(n))
}

/// `Environment.getNamespaces env`: an iterator over every namespace of `env`,
/// `namespacesExt.getState env |>.iter.map (·.1)` (the state's `SMap.iter`, whose pairs `map`
/// projects to their names without a state of its own, so the iterator is the `SMap`'s).
#[lean_obj::lean_export("Lean.Environment.getNamespaces")]
pub fn get_namespaces(env: LeanEnvironment) -> Iter<Obj, Name> {
    Iter::from_obj(with_state(&env, smap_iter))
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
