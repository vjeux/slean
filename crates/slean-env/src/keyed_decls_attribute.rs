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

// ----- `KeyedDeclsAttribute.init` (its closures paps of its exported lambdas) -----

type CoreResult<T> = Result<T, lean_types::lean::exception::Exception>;
type LOption<T> = lean_types::Option<T>;
use crate::exports::lean_keyeddeclsattribute::originals as orig;
use lean_types::lean::keyed_decls_attribute::Def;

/// `init`'s `finalizeImport` (`_lam_0`): `id`.
pub fn kda_finalize_lam(s: &Obj) -> Obj {
    s.clone()
}

/// `init`'s `ofOLeanEntry` (`_lam_1`, given the definition; an `ImportM` action returning its
/// `EST.Out` cell): the entry's value by `evalConstCheck`, through the original.
pub fn kda_of_olean_entry_lam(df: Obj, s: &Obj, entry: Obj, ctx: &Obj) -> Obj {
    orig::kda_of_olean_entry_lam(df, s, entry, ctx)
}

/// `init`'s `toOLeanEntry` (`_lam_2`): `(·.toOLeanEntry)`.
pub fn kda_to_olean_entry_lam(e: &Obj) -> Obj {
    Entry::cast_ref(e).to_o_lean_entry().clone().into_obj()
}

/// `init`'s `exportEntry?` (`_lam_3`): the entry at every level.
pub fn kda_export_entry_lam(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi};
    let e = LOption::some(e);
    OLeanEntries::<LOption<Obj>>::mk(e.clone(), e.clone(), e).into_obj()
}

lean_obj::import! {
    /// `IO.mkRef a` (`ST.Prim.mkRef`).
    fn st_mk_ref_k(a: Obj) -> Obj = "lean_st_mk_ref";
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_k(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `init`'s `mkInitial` (`_lam_4`, given the table's reference; an `IO` action returning its
/// `EST.Out` cell): `return mkStateOfTable (← tableRef.get)`.
pub fn kda_mk_initial_lam(table_ref: &Obj) -> Obj {
    let t = st_ref_get_k(table_ref);
    lean_obj::closure::est_out(Ok(mk_state_of_table(t).into_obj()))
}

/// `init`'s attribute `add` (`_lam_5`): through the original (`evalKey`, `evalConstCheck`, the
/// scoped entry, `onAdded`).
#[allow(clippy::too_many_arguments)]
pub fn kda_add_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    attr_decl_name: Obj,
    eval_key: Obj,
    b0: u8,
    value_type_name: Obj,
    b1: u8,
    ext: Obj,
    on_added: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    orig::kda_add_lam(
        m,
        attr_decl_name,
        eval_key,
        b0,
        value_type_name,
        b1,
        ext,
        on_added,
        decl,
        stx,
        kind,
    )
}

/// `init`'s attribute `erase` (`_lam_7`): through the original.
pub fn kda_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: Obj,
    inh: &Obj,
    b0: u8,
    name: Obj,
    decl: Obj,
) -> CoreResult<Obj> {
    orig::kda_erase_lam(m, ext, inh, b0, name, decl)
}

/// `init`'s builtin attribute `add` (`_lam_8`): through the original (`declareBuiltin`).
#[allow(clippy::too_many_arguments)]
pub fn kda_builtin_add_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    eval_key: Obj,
    b1: u8,
    value_type_name: Obj,
    builtin_name: Obj,
    attr_decl_name: Obj,
    on_added: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    orig::kda_builtin_add_lam(
        m,
        eval_key,
        b1,
        value_type_name,
        builtin_name,
        attr_decl_name,
        on_added,
        decl,
        stx,
        kind,
    )
}

/// `init`'s builtin attribute `erase` (`_lam_9`, given its name): the default, ``Attribute
/// `[name]` cannot be erased``.
pub fn kda_builtin_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
    _decl: &Obj,
) -> CoreResult<Obj> {
    crate::attributes::throw_cannot_be_erased(m, &Name::from_obj(name))
}

lean_obj::import! {
    pap fn kda_finalize_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__0___boxed" / 1;
    pap fn kda_of_olean_entry_lam_pap(df: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__1___boxed" / 5;
    pap fn kda_to_olean_entry_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__2___boxed" / 1;
    pap fn kda_export_entry_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__3___boxed" / 2;
    pap fn kda_mk_initial_lam_pap(table_ref: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__4___boxed" / 2;
    pap fn kda_add_lam_pap(attr_decl_name: Obj, eval_key: Obj, b0: Obj, value_type_name: Obj, b1: Obj, ext: Obj, on_added: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__5___boxed" / 13;
    pap fn kda_erase_lam_pap(ext: Obj, inh: Obj, b0: Obj, name: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__7___boxed" / 8;
    pap fn kda_builtin_add_lam_pap(eval_key: Obj, b1: Obj, value_type_name: Obj, builtin_name: Obj, attr_decl_name: Obj, on_added: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__8___boxed" / 12;
    pap fn kda_builtin_erase_lam_pap(builtin_name: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__9___boxed" / 5;
    pap fn kda_insert_pap() -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_ExtensionState_insert___redArg" / 2;
}

/// The `Inhabited (ExtensionState γ)` default the attribute's `erase` reads the state with.
static KDA_DEFAULT_STATE: LeanLazy<Obj> = LeanLazy::new(|| {
    ExtensionState::<Obj>::mk(
        List::nil(),
        Table::empty().into_obj(),
        NameSet::empty().into_obj(),
        NameSet::empty().into_obj(),
    )
    .into_obj()
});

static S_BUILTIN_PREFIX: LeanLazy<lean_obj::LString> =
    LeanLazy::new(|| lean_obj::LString::new("(builtin) "));

/// `KeyedDeclsAttribute.init df attrDeclName`: the table's reference, the scoped extension of the
/// entries, the builtin attribute (unless `df.builtinName` is anonymous) and the attribute.
pub fn init(
    df: Def<Obj>,
    attr_decl_name: Name,
) -> Result<KeyedDeclsAttribute<Obj>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi, AttributeImplCore,
        AttributeImplCoreApi,
    };
    use lean_types::lean::keyed_decls_attribute::{DefApi, KeyedDeclsAttributeApi};
    use lean_types::lean::scoped_env_extension::{
        ScopedEnvExtensionDescr, ScopedEnvExtensionDescrApi,
    };
    let after_compilation = || AttributeApplicationTime::AfterCompilation;
    let table_ref = st_mk_ref_k(Table::empty().into_obj());
    let d = ScopedEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        attr_decl_name.clone(),
        kda_mk_initial_lam_pap(table_ref.clone()).into_obj(),
        kda_of_olean_entry_lam_pap(df.clone().into_obj()).into_obj(),
        kda_to_olean_entry_lam_pap().into_obj(),
        kda_insert_pap().into_obj(),
        kda_finalize_lam_pap().into_obj(),
        kda_export_entry_lam_pap().into_obj(),
        false,
        false,
        LOption::none(),
    );
    let ext = scoped::register_scoped_env_extension_unsafe(d)?.into_obj();
    if !matches!(
        df.builtin_name().view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        let add = kda_builtin_add_lam_pap(
            df.eval_key().clone(),
            Obj::boxed(1),
            df.value_type_name().clone().into_obj(),
            df.builtin_name().clone().into_obj(),
            attr_decl_name.clone().into_obj(),
            df.on_added().clone(),
        );
        let erase = kda_builtin_erase_lam_pap(df.builtin_name().clone().into_obj());
        let descr = S_BUILTIN_PREFIX.get().clone().append(df.descr().as_str());
        let core = AttributeImplCore::mk(
            attr_decl_name.clone(),
            df.builtin_name().clone(),
            descr,
            after_compilation(),
        );
        crate::attributes::register_builtin_attribute(AttributeImpl::mk(
            core,
            add.into_obj(),
            erase.into_obj(),
        ))?;
    }
    let add = kda_add_lam_pap(
        attr_decl_name.clone().into_obj(),
        df.eval_key().clone(),
        Obj::boxed(0),
        df.value_type_name().clone().into_obj(),
        Obj::boxed(1),
        ext.clone(),
        df.on_added().clone(),
    );
    let erase = kda_erase_lam_pap(
        ext.clone(),
        KDA_DEFAULT_STATE.get().clone(),
        Obj::boxed(0),
        df.name().clone().into_obj(),
    );
    let core = AttributeImplCore::mk(
        attr_decl_name,
        df.name().clone(),
        df.descr().clone(),
        after_compilation(),
    );
    crate::attributes::register_builtin_attribute(AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
    ))?;
    Ok(KeyedDeclsAttribute::mk(df, table_ref, ext))
}
