//! Lean/KeyedDeclsAttribute.lean: the attribute-table lookups behind macro, elaborator and
//! delaborator dispatch (`getEntries`, `getValues`) and `ExtensionState.insert`. Registration,
//! `erase` and `mkStateOfTable` stay Lean's.

use crate::env::scoped_env_extension as scoped;
use lean_obj::monad::Keeper;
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
use slean_rt::containers::{PersistentHashSetExt, SMapExt};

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
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.ExtensionState.insert", erased = [0], red_arg(x1, x2))]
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
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.addBuiltin", erased = [0], io, boxed, red_arg(x1 borrowed, x2, x3, x4, void), red_arg_boxed)]
pub fn add_builtin(
    attr: &KeyedDeclsAttribute<Obj>,
    key: Name,
    decl_name: Name,
    value: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::keyed_decls_attribute::OLeanEntry;
    let v = Entry::mk(OLeanEntry::mk(key, decl_name), true, value);
    let r = attr.table_ref();
    let table = table_of(r);
    if lean_obj::session::bound() {
        // (a session has a table of its own: no other may insert this)
        flush_pending(r);
        table.modify(|t| table_insert(Table::from_obj(t), v).into_obj());
        return Ok(());
    }
    let mut pending = PENDING.lock().unwrap_or_else(|e| e.into_inner());
    match pending.iter_mut().find(|(t, _)| t.get().ptr_eq(r)) {
        Some((_, es)) => es.push(lean_obj::Shared::new(v)),
        None => {
            pending.push((
                lean_obj::Shared::new(r.clone()),
                vec![lean_obj::Shared::new(v)],
            ));
            table.unsettled(Keeper::BuiltinEntries, flush_pending);
        }
    }
    Ok(())
}

/// The reference holding an attribute's builtin table.
fn table_of(table_ref: &Obj) -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(table_ref.clone()).expect("tableRef: an IO.Ref")
}

/// Builtin entries added since their table was last read, by table reference (spec 017 FR24).
/// `addBuiltin` inserts into the table its `IO.Ref` holds, and the reference is persistent (a
/// `builtin_initialize`'s), so that table is multi-threaded and never exclusive: each insertion
/// would copy it (Lean's #17072: the hundreds of builtin elaborators, parenthesizers, … made it
/// quadratic). The entries wait here instead, and are inserted together, in their order, when the
/// table is read, by `mkInitial` or by a program's own code (spec 017 FR72): the table read is the
/// one the insertions build one by one. Each entry keeps its reference alive, so the reference's
/// address is never reused while it has entries waiting. Those a session adds (Lake's modules add
/// theirs in Lake's, spec 044 FR45) go to its own copy of the table at once, and none waits any more
/// when the first session starts.
static PENDING: crate::sync::Mutex<Vec<(lean_obj::Shared<Obj>, Vec<lean_obj::Shared<Entry>>)>> =
    crate::sync::Mutex::new(Vec::new());

/// Inserts the entries waiting for the table in `table_ref` (spec 017 FR24), in their order: the
/// table taken out of the reference is copied by the first insertion only (the rest update the
/// copy in place), then put back.
pub(crate) fn flush_pending(table_ref: &Obj) {
    // (held until the table has them: another reader waits for it)
    let mut pending = PENDING.lock().unwrap_or_else(|e| e.into_inner());
    let Some(i) = pending.iter().position(|(t, _)| t.get().ptr_eq(table_ref)) else {
        return;
    };
    let (_, entries) = pending.swap_remove(i);
    let table = table_of(table_ref);
    table.modify(|t| {
        entries
            .into_iter()
            .fold(Table::from_obj(t), |t, e| table_insert(t, e.into_inner()))
            .into_obj()
    });
    table.settled(Keeper::BuiltinEntries);
}

/// Inserts every builtin entry still waiting (spec 017 FR24) into its table, through the table's
/// reference: the environment loader calls it before and after the modules' initializers run
/// (finalizing an import, extending a kept one), so that their table writes go through the
/// tables' references.
pub fn flush_all_pending() {
    let tables: Vec<Obj> = PENDING
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .map(|(t, _)| t.get().clone())
        .collect();
    for t in &tables {
        flush_pending(t);
    }
}

/// `KeyedDeclsAttribute.mkStateOfTable table`: the table and the names of its declarations
/// (folded as `SMap.fold` does: the stage-1 hash map, then the stage-2 persistent map).
pub fn mk_state_of_table(table: Obj) -> ExtensionState<Obj> {
    let table = Table::from_obj(table);
    use lean_types::lean::data::s_map::SMapApi;
    use slean_rt::containers::{HashMapExt, PersistentHashMapExt};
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
use lean_types::lean::keyed_decls_attribute::Def;

/// `init`'s `finalizeImport` (`_lam_0`): `id`.
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_0", boxed)]
pub fn kda_finalize_lam(s: &Obj) -> Obj {
    s.clone()
}

/// `init`'s `ofOLeanEntry` (`_lam_1`, given the definition; an `ImportM` action returning its
/// `EST.Out` cell): the entry with its value, by `evalConstCheck` in the importing environment.
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_1", world, boxed)]
pub fn kda_of_olean_entry_lam(df: Obj, _s: &Obj, entry: Obj, ctx: &Obj) -> Obj {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::environment::ContextApi;
    use lean_types::lean::keyed_decls_attribute::{DefApi, OLeanEntry};
    let df = Def::<Obj>::from_obj(df);
    let entry = OLeanEntry::from_obj(entry);
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    let r = crate::env::environment::eval_const_check(
        ctx.env().clone(),
        ctx.opts(),
        df.value_type_name().clone(),
        entry.decl_name().clone(),
    );
    let r = lean_types::init::prelude::Except::<lean_obj::LString, Obj>::from_obj(r);
    match r.view() {
        ExceptView::Ok { a0 } => {
            let e = AttributeEntry::<Obj>::mk(entry.clone(), false, a0.clone());
            lean_obj::closure::est_out(Ok(e.into_obj()))
        }
        ExceptView::Error { a0 } => lean_obj::closure::est_out(Err(
            slean_init::system::init::system::io_error::user_error(a0.clone()).into_obj(),
        )),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `init`'s `toOLeanEntry` (`_lam_2`): `(·.toOLeanEntry)`.
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_2", boxed)]
pub fn kda_to_olean_entry_lam(e: &Obj) -> Obj {
    Entry::cast_ref(e).to_o_lean_entry().clone().into_obj()
}

/// `init`'s `exportEntry?` (`_lam_3`): the entry at every level.
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_3", boxed)]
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
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_4", world, boxed)]
pub fn kda_mk_initial_lam(table_ref: &Obj) -> Obj {
    flush_pending(table_ref);
    let t = st_ref_get_k(table_ref);
    lean_obj::closure::est_out(Ok(mk_state_of_table(t).into_obj()))
}

/// `evalConstCheck γ typeName constName` in `CoreM` (Lean/MonadEnv.lean): a constant with a
/// compile error aborts the command; otherwise `Environment.evalConstCheck`, its error message
/// thrown.
fn core_eval_const_check(
    m: &mut lean_types::monad::CoreM<'_>,
    type_name: Name,
    const_name: Name,
) -> CoreResult<Obj> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::exception::{Exception, ExceptionApi};
    let env = m.with_state(|s| s.env().clone());
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(
        env.clone(),
        const_name.clone(),
    ) {
        // `Elab.throwAbortCommand`
        return Err(Exception::internal(
            crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
                .get()
                .clone(),
            lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
        ));
    }
    let opts = crate::env::core_m_ops::checked_options(m.ctx());
    let r = crate::env::environment::eval_const_check(env, &opts, type_name, const_name);
    let r = lean_types::init::prelude::Except::<lean_obj::LString, Obj>::from_obj(r);
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(a0.clone());
            crate::env::attributes::core_throw_error(m, msg)
        }
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `init`'s attribute `add` (`_lam_5`): the declaration checked to be `meta`, its key, its value
/// by `evalConstCheck` (none for a declaration depending on `sorry`), the scoped entry, then
/// `onAdded`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.init._redArg._lam_5",
    via = "Lean.Core.CoreM",
    boxed
)]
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
    use lean_types::lean::core_m::{ContextApi, StateApi};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::keyed_decls_attribute::OLeanEntry;
    let decl = Name::from_obj(decl);
    crate::env::attributes::ensure_attr_decl_is_meta(
        m,
        Name::from_obj(attr_decl_name),
        decl.clone(),
        lean_types::lean::attributes::AttributeKind::from_repr(kind),
    )?;
    let key = lean_obj::closure::Closure::cast_ref(&eval_key)
        .call(m, vec![Obj::boxed(b0 as usize), stx])
        .map_err(Exception::from_obj)?;
    let env = m.with_state(|s| s.env().clone());
    if crate::compiler_ir::compiler::ir::compiler_m::get_sorry_dep(env, decl.clone())
        .get()
        .is_some()
    {
        return Ok(Obj::boxed(0));
    }
    let val = core_eval_const_check(m, Name::from_obj(value_type_name), decl.clone())?;
    let key = Name::from_obj(key);
    let entry = AttributeEntry::<Obj>::mk(OLeanEntry::mk(key.clone(), decl.clone()), b1 != 0, val);
    // `ext.add entry kind`: `modifyEnv (ext.addCore · entry kind (← getCurrNamespace))`
    let ns = {
        use lean_types::lean::core_m::ColdApi;
        m.ctx().to_cold().curr_namespace().clone()
    };
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let kind = match kind {
        0 => lean_types::lean::attributes::AttributeKind::Global,
        1 => lean_types::lean::attributes::AttributeKind::Local,
        _ => lean_types::lean::attributes::AttributeKind::Scoped,
    };
    m.state().update(|s| {
        use lean_types::lean::core_m::{Cache, CacheApi};
        use slean_rt::containers::PersistentHashMapExt;
        let env = scoped::add_core(
            s.env().clone(),
            ext.clone(),
            entry.clone().into_obj(),
            kind.clone(),
            ns.clone(),
        );
        s.with_env(env).with_cache(Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        ))
    });
    lean_obj::closure::Closure::cast_ref(&on_added)
        .call(
            m,
            vec![Obj::boxed(b0 as usize), decl.into_obj(), key.into_obj()],
        )
        .map_err(Exception::from_obj)
}

static M_CANNOT_ERASE_ATTR: LeanLazy<crate::env::attributes::Md> = LeanLazy::new(|| {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
        "Cannot erase attribute `",
    ))
});
static M_COLON_BACKTICK: LeanLazy<crate::env::attributes::Md> = LeanLazy::new(|| {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new("`: `"))
});
static M_DOES_NOT_HAVE: LeanLazy<crate::env::attributes::Md> = LeanLazy::new(|| {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
        "` does not have this attribute",
    ))
});

/// `ExtensionState.erase s attrName declName`: the declaration erased (an error when it does not
/// have the attribute).
pub fn extension_state_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    s: ExtensionState<Obj>,
    attr_name: Name,
    decl_name: Name,
) -> CoreResult<ExtensionState<Obj>> {
    use lean_types::lean::message::{MessageData, MessageDataApi};
    let decl_names = NameSet::cast_ref(s.decl_names()).clone();
    if !decl_names.contains(&decl_name) {
        let msg = MessageData::compose(
            M_CANNOT_ERASE_ATTR.get().clone(),
            crate::data::vocab::message::message_of_name(attr_name),
        );
        let msg = MessageData::compose(msg, M_COLON_BACKTICK.get().clone());
        let msg = MessageData::compose(
            msg,
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
        );
        let msg = MessageData::compose(msg, M_DOES_NOT_HAVE.get().clone());
        return crate::env::attributes::core_throw_error(m, msg);
    }
    let erased = NameSet::cast_ref(s.erased())
        .clone()
        .insert(decl_name.clone());
    Ok(s.with_erased(erased.into_obj())
        .with_decl_names(decl_names.erase(&decl_name).into_obj()))
}

/// `init`'s `fun _ => s` (`_lam_6`, given `s`).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init._redArg._lam_6", boxed)]
pub fn kda_const_lam(s: &Obj, _x: &Obj) -> Obj {
    s.clone()
}

/// `init`'s attribute `erase` (`_lam_7`): the declaration erased from the extension's state.
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.init._redArg._lam_7",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn kda_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    ext: Obj,
    inh: &Obj,
    gen_recorded: u8,
    name: Obj,
    decl: Obj,
) -> CoreResult<Obj> {
    use lean_types::lean::core_m::StateApi;
    let ext_t = ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let env = m.with_state(|s| s.env().clone());
    let mode = ext_t.ext().to_env_extension().async_mode().clone();
    let s = scoped::get_state(
        &Inhabited::mk(inh.clone()),
        &ext_t,
        env,
        &mode,
        gen_recorded != 0,
    );
    let s = extension_state_erase(
        m,
        ExtensionState::from_obj(s),
        Name::from_obj(name),
        Name::from_obj(decl),
    )?;
    let f = kda_const_lam_pap(s.into_obj()).into_obj();
    m.state().update(|st| {
        use lean_types::lean::core_m::{Cache, CacheApi};
        use slean_rt::containers::PersistentHashMapExt;
        let env = scoped::modify_state(ext_t.clone(), st.env().clone(), f.clone());
        st.with_env(env).with_cache(Cache::mk(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        ))
    });
    Ok(Obj::boxed(0))
}

/// `init`'s builtin attribute `add` (`_lam_8`, given `evalKey`, `true`, the value type, the builtin
/// attribute's name, the attribute's declaration and `onAdded`): global only; the key evaluated;
/// a declaration of the value type registered by `declareBuiltin` as
/// `addBuiltin valueType attrDecl key declName decl`, then `onAdded`; another type is
/// `throwAttrDeclNotOfExpectedType`'s error.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.init._redArg._lam_8",
    via = "Lean.Core.CoreM",
    boxed
)]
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
    use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
    let builtin_name = Name::from_obj(builtin_name);
    // `AttributeKind.global` is 0
    if kind != 0 {
        crate::env::attributes::throw_attr_must_be_global::<()>(m, &builtin_name, kind)?;
    }
    let key = lean_obj::closure::Closure::cast_ref(&eval_key)
        .call(m, vec![Obj::boxed(b1 as usize), stx])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let decl_name = Name::from_obj(decl);
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let value_type = Name::from_obj(value_type_name);
    let cnst = |n: Name| Expr::r#const(n, List::nil());
    let expected = cnst(value_type.clone());
    match ty.view() {
        ExprView::Const { decl_name: c, .. } if c == &value_type => {
            let key_name = Name::from_obj(key.clone());
            let args = [
                cnst(value_type.clone()),
                cnst(Name::from_obj(attr_decl_name)),
                crate::data::vocab::to_expr::name_to_expr_aux(key_name),
                crate::data::vocab::to_expr::name_to_expr_aux(decl_name.clone()),
                cnst(decl_name.clone()),
            ];
            let val = args
                .into_iter()
                .fold(cnst(N_ADD_BUILTIN.get().clone()), Expr::app);
            crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl_name.clone(), val)?;
            lean_obj::closure::Closure::cast_ref(&on_added)
                .call(m, vec![Obj::boxed(b1 as usize), decl_name.into_obj(), key])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        }
        _ => {
            let msg = crate::env::attributes::rest_entries::attr_decl_not_of_expected_type_msg(
                builtin_name,
                decl_name,
                ty,
                expected,
            );
            crate::env::attributes::core_throw_error(m, msg)
        }
    }
}

crate::static_name! {
    N_ADD_BUILTIN = "Lean.KeyedDeclsAttribute.addBuiltin";
}

/// `init`'s builtin attribute `erase` (`_lam_9`, given its name): the default, ``Attribute
/// `[name]` cannot be erased``.
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.init._redArg._lam_9",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn kda_builtin_erase_lam(
    m: &mut lean_types::monad::CoreM<'_>,
    name: Obj,
    _decl: &Obj,
) -> CoreResult<Obj> {
    crate::env::attributes::throw_cannot_be_erased(m, &Name::from_obj(name))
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
    pap fn kda_const_lam_pap(s: Obj) -> lean_obj::closure::Closure =
        "l_Lean_KeyedDeclsAttribute_init___redArg___lam__6___boxed" / 2;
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
/// spec 011 FR31: the names of the scoped extensions [`init`] registered: their import is a fold of
/// `insert`s from the builtin table (`finalizeImport` is `id`, `ofOLeanEntry` evaluates its
/// entry's declaration), so an extended import continues it from the base's state.
static KEYED: crate::sync::Mutex<Vec<String>> = crate::sync::Mutex::new(Vec::new());

/// spec 011 FR31: whether `name` is the scoped extension of a keyed declarations attribute.
pub fn is_keyed(name: &str) -> bool {
    KEYED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .any(|n| n == name)
}

#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.init", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn init(
    df: Def<Obj>,
    attr_decl_name: Name,
) -> Result<KeyedDeclsAttribute<Obj>, lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi, AttributeImplCore,
        AttributeImplCoreApi,
    };
    use lean_types::lean::keyed_decls_attribute::{DefApi, KeyedDeclsAttributeApi};
    let after_compilation = || AttributeApplicationTime::AfterCompilation;
    let table_ref = st_mk_ref_k(Table::empty().into_obj());
    let d = crate::env::scoped_env_extension::scoped_env_ext_descr_mk::<Obj, Obj, Obj>(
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
    KEYED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(crate::env::module_data::name_string(&attr_decl_name));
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
        crate::env::attributes::register_builtin_attribute(AttributeImpl::mk(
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
    crate::env::attributes::register_builtin_attribute(AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
    ))?;
    Ok(KeyedDeclsAttribute::mk(df, table_ref, ext))
}

/// `evalIdentKey stx` (`AttrM`): the attribute's identifier as the key; for a constant, its
/// module recorded as a (non-`meta`) extra use and, with info trees on, its constant info added
/// (`Elab.addConstInfo`, slean-elab's port through `CoreM`'s instances).
#[lean_obj::lean_export("Lean.KeyedDeclsAttribute.evalIdentKey", boxed)]
pub fn eval_ident_key(
    m: &mut lean_types::monad::CoreM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> CoreResult<Name> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let stx = crate::env::attributes::get_ident(m, stx)?;
    let kind = slean_init::core_data::init::prelude::syntax_get_id(&stx);
    let env = m.with_state(|s| s.env().clone());
    if crate::env::environment::contains(env, kind.clone(), true) {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &kind, false)?;
        if m.with_state(|s| s.info_state().enabled()) {
            let act = crate::elab::info_tree::main::add_const_info_entry(
                crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
                    .get()
                    .clone(),
                crate::lean_globals::lean::core_m::INST_MONAD_INFO_TREE_CORE_M
                    .get()
                    .clone(),
                crate::lean_globals::lean::core_m::INST_MONAD_ENV_CORE_M
                    .get()
                    .clone(),
                crate::env::label_attribute::CORE_MONAD_ERROR.get().clone(),
                stx,
                kind.clone(),
                lean_types::Option::none(),
            );
            lean_obj::closure::Closure::cast_ref(&act)
                .call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
        }
    }
    Ok(kind)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "keyed_decls_attribute/derived.rs"]
pub mod derived;
