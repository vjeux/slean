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

/// `Table.insert table v` (private): `v` in front of its key's entries.
fn table_insert(table: Table, v: Entry) -> Table {
    let key = v.to_o_lean_entry().key().clone();
    match table.find(&key).cloned() {
        Some(vs) => table.insert(key, List::cons(v, vs)),
        None => table.insert(key, List::cons(v, List::nil())),
    }
}

/// `KeyedDeclsAttribute.addBuiltin attr key declName value`: a builtin entry in the attribute's
/// table.
pub fn add_builtin(
    attr: &KeyedDeclsAttribute<Obj>,
    key: Name,
    decl_name: Name,
    value: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::keyed_decls_attribute::OLeanEntry;
    let r = lean_obj::monad::LeanRef::new(attr.table_ref().clone()).expect("tableRef: an IO.Ref");
    let table = Table::from_obj(r.get());
    let v = Entry::mk(OLeanEntry::mk(key, decl_name), true, value);
    r.set(table_insert(table, v).into_obj());
    Ok(())
}

/// `KeyedDeclsAttribute.mkStateOfTable table`: the table and the names of its declarations
/// (folded as `SMap.fold` does: the stage-1 hash map, then the stage-2 persistent map).
pub fn mk_state_of_table(table: Obj) -> ExtensionState<Obj> {
    let table = Table::from_obj(table);
    use lean_containers::{HashMapExt, PersistentHashMapExt};
    use lean_types::lean::data::s_map::SMapApi;
    type Map2 = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, List<Entry>>;
    let step = |s: NameSet, _k: &Name, es: &List<Entry>| {
        es.iter()
            .fold(s, |s, e| s.insert(e.to_o_lean_entry().decl_name().clone()))
    };
    let s = table.map1().fold(NameSet::empty(), step);
    let decl_names = Map2::cast_ref(table.map2()).foldl(s, step);
    ExtensionState::mk(
        List::nil(),
        table.into_obj(),
        decl_names.into_obj(),
        NameSet::empty().into_obj(),
    )
}
