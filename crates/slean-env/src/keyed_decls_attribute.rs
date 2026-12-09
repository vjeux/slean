//! Lean/KeyedDeclsAttribute.lean: the attribute-table lookups behind macro, elaborator and
//! delaborator dispatch (`getEntries`, `getValues`) and `ExtensionState.insert`. Registration,
//! `erase` and `mkStateOfTable` stay Lean's.

use crate::scoped_env_extension as scoped;
use lean_containers::{PersistentHashSetExt, SMapExt};
use lean_obj::{LeanLazy, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi};
use lean_types::lean::keyed_decls_attribute::{
    AttributeEntry, AttributeEntryApi, ExtensionState, ExtensionStateApi, KeyedDeclsAttribute,
    KeyedDeclsAttributeApi, OLeanEntryApi,
};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
use lean_types::prelude::*;

type Entry = AttributeEntry<Obj>;
type Table = SMap<Name, List<Entry>>;
type NameSet = PersistentHashSet<Name>;

/// `ExtensionState`'s `Inhabited` default (`{}`), built once (spec 002 FR16).
static STATE_DEFAULT: LeanLazy<Obj> = LeanLazy::new(|| {
    ExtensionState::<Obj>::mk(
        List::nil(),
        Table::empty().into_obj(),
        NameSet::empty().into_obj(),
        NameSet::empty().into_obj(),
    )
    .into_obj()
});

fn state(attr: &KeyedDeclsAttribute<Obj>, env: LeanEnvironment) -> ExtensionState<Obj> {
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(attr.ext());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let inst = Inhabited::mk(STATE_DEFAULT.get().clone());
    ExtensionState::from_obj(scoped::state_ref(&inst, ext, &env, &mode, false))
}
fn entries(attr: &KeyedDeclsAttribute<Obj>, env: LeanEnvironment, key: &Name) -> List<Entry> {
    let s = state(attr, env);
    let attrs = Table::cast_ref(s.table())
        .find(key)
        .cloned()
        .unwrap_or_else(List::nil);
    let erased = NameSet::cast_ref(s.erased());
    if erased.is_empty() {
        attrs
    } else {
        List::from_vec(
            attrs
                .iter()
                .filter(|e| !erased.contains(e.to_o_lean_entry().decl_name()))
                .cloned()
                .collect(),
        )
    }
}
/// `KeyedDeclsAttribute.getEntries attr env key`: the key's entries, erased ones dropped.
pub fn get_entries(
    attr: &KeyedDeclsAttribute<Obj>,
    env: LeanEnvironment,
    key: &Name,
) -> List<Entry> {
    entries(attr, env, key)
}
/// `KeyedDeclsAttribute.getValues attr env key`.
pub fn get_values(attr: &KeyedDeclsAttribute<Obj>, env: LeanEnvironment, key: &Name) -> List<Obj> {
    List::from_vec(
        entries(attr, env, key)
            .iter()
            .map(|e| e.value().clone())
            .collect(),
    )
}
/// `KeyedDeclsAttribute.ExtensionState.insert s v`.
pub fn extension_state_insert(s: ExtensionState<Obj>, v: Entry) -> ExtensionState<Obj> {
    let key = v.to_o_lean_entry().key().clone();
    let decl = v.to_o_lean_entry().decl_name().clone();
    let table = Table::from_obj(s.table().clone());
    let table = match table.find(&key).cloned() {
        Some(vs) => table.insert(key, List::cons(v.clone(), vs)),
        None => table.insert(key, List::cons(v.clone(), List::nil())),
    };
    let new_entries = List::cons(v.to_o_lean_entry().clone(), s.new_entries().clone());
    let decl_names = NameSet::from_obj(s.decl_names().clone()).insert(decl.clone());
    let erased = NameSet::from_obj(s.erased().clone()).erase(&decl);
    ExtensionState::mk(
        new_entries,
        table.into_obj(),
        decl_names.into_obj(),
        erased.into_obj(),
    )
}
