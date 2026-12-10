//! Port of Lean v4.36.0's `src/Lean/Linter/Init.lean` (Copyright Lars König, Apache 2.0) on
//! lean-obj's safe API: reading linter options (`getLinterAll`, `getLinterValue`,
//! `isLinterEnabledByOptions`, `LinterOptions.getSet`), which every linter runs on every command.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi};
use lean_types::prelude::*;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `o.get? n` at `Bool`: the option's value when it is set to a Boolean.
pub fn get_bool_q(o: &Options, n: &Name) -> Option<bool> {
    match lean_calls::lean::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => Some(v),
            _ => None,
        },
        None => None,
    }
}

/// `o.get n defValue` at `Bool`.
pub fn get_bool(o: &Options, n: &Name, def: bool) -> bool {
    match lean_calls::lean::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `LinterOptions.getSet o opt` by the option's name: the linter sets the option belongs to.
pub fn get_set(o: &LinterOptions, opt_name: &Name) -> Vec<Name> {
    let found: lean_types::Option<LArray<Name>> =
        lean_calls::lean::data::name_map::basic::find_q(o.linter_sets(), opt_name);
    match found.get() {
        Some(a) => a.iter().cloned().collect(),
        None => Vec::new(),
    }
}

/// `getLinterAll o defValue`.
pub fn get_linter_all(o: &LinterOptions, def: bool) -> bool {
    get_bool(o.to_options(), &name(&["linter", "all"]), def)
}

fn any_set_on(o: &LinterOptions, sets: &[Name]) -> bool {
    sets.iter()
        .any(|n| get_bool_q(o.to_options(), n) == Some(true))
}

/// `getLinterValue opt o`: the option, else `linter.all`, else whether a set enabling it is on,
/// else its default.
pub fn get_linter_value(opt_name: &Name, def_value: bool, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, opt_name)) || def_value;
    get_bool(o.to_options(), opt_name, get_linter_all(o, all_default))
}

/// `isLinterEnabledByOptions name o`.
pub fn is_linter_enabled_by_options(n: &Name, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, n));
    get_bool(o.to_options(), n, get_linter_all(o, all_default))
}

// ---------------------------------------------------------------------------------------------
// Linter sets (Init.lean: insertLinterSetEntry, addBuiltinLinterSet, LinterOptions.getSet)

type LinterSets = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, LArray<Name>>;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

lean_obj::global! {
    /// `builtinLinterSetsRef : IO.Ref (Array (Name × NameSet))`.
    pub static BUILTIN_LINTER_SETS_REF: lean_obj::Obj = "l_Lean_Linter_builtinLinterSetsRef";
}

/// `insertLinterSetEntry map setName options`: `setName` added to the sets of every linter of
/// `options`, in order.
pub fn insert_linter_set_entry(map: LinterSets, set_name: &Name, options: &NameSet) -> LinterSets {
    use lean_containers::tree_map::TreeMapExt;
    use lean_containers::tree_set::TreeSetExt;
    let cmp = lean_containers::name::quick_cmp;
    options.foldl(map, |map, linter| {
        let sets = map
            .get(cmp, linter)
            .cloned()
            .unwrap_or_default()
            .push(set_name.clone());
        map.insert(cmp, linter.clone(), sets)
    })
}

/// `addBuiltinLinterSet setName linterNames`.
pub fn add_builtin_linter_set(
    set_name: Name,
    linter_names: NameSet,
) -> Result<(), lean_types::init::system::io_error::Error> {
    type Entries = LArray<lean_types::Prod<Name, NameSet>>;
    let r = lean_obj::monad::LeanRef::<Entries>::new(BUILTIN_LINTER_SETS_REF.get().clone())
        .ok_or_else(|| {
            lean_calls::init::system::io_error::user_error(LString::new("not an IO.Ref"))
        })?;
    r.modify(|a| a.push(lean_types::Prod::new(set_name, linter_names)));
    Ok(())
}

/// Port entries of the linter sets.
pub mod set_entries {
    use super::*;

    /// `insertLinterSetEntry`.
    pub fn insert_linter_set_entry(
        map: lean_obj::Obj,
        set_name: Name,
        options: NameSet,
    ) -> lean_obj::Obj {
        super::insert_linter_set_entry(LinterSets::from_obj(map), &set_name, &options).into_obj()
    }
    /// `addBuiltinLinterSet`.
    pub fn add_builtin_linter_set(
        set_name: Name,
        linter_names: NameSet,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_builtin_linter_set(set_name, linter_names)
    }
    /// `LinterOptions.getSet o opt`.
    pub fn get_set(
        o: &LinterOptions,
        opt: &lean_types::lean::data::options::Option<lean_obj::Obj>,
    ) -> LArray<Name> {
        use lean_types::lean::data::options::OptionApi as _;
        LArray::from_vec(super::get_set(o, opt.name()))
    }
}

// ---------------------------------------------------------------------------------------------
// Environment linter options and the linter tag (Init.lean: addEnvLinterOption,
// linterMessageTag, MessageData.isLinterMessage)

lean_obj::global! {
    /// `envLinterOptionsRef : IO.Ref (Array (Lean.Option Bool))`.
    pub static ENV_LINTER_OPTIONS_REF: lean_obj::Obj = "l_Lean_Linter_envLinterOptionsRef";
}

/// `addEnvLinterOption opt`.
pub fn add_env_linter_option(
    opt: lean_obj::Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::<LArray<lean_obj::Obj>>::new(
        ENV_LINTER_OPTIONS_REF.get().clone(),
    )
    .ok_or_else(|| lean_calls::init::system::io_error::user_error(LString::new("not an IO.Ref")))?;
    r.modify(|a| a.push(opt));
    Ok(())
}

/// `linterMessageTag`: `Lean.Linter._linter`.
pub fn linter_message_tag() -> Name {
    ["Lean", "Linter", "_linter"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `MessageData.isLinterMessage msg`: tagged by `logLint`.
pub fn is_linter_message(msg: &lean_types::lean::message::MessageData) -> bool {
    let tag = linter_message_tag();
    crate::unused_variables::message_has_tag(msg, &|n| *n == tag)
}

/// Port entries of the environment linter options and the linter tag.
pub mod tag_entries {
    use super::*;

    /// `addEnvLinterOption`.
    pub fn add_env_linter_option(
        opt: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_env_linter_option(opt.into_obj())
    }
    /// `linterMessageTag`.
    pub fn linter_message_tag() -> Name {
        super::linter_message_tag()
    }
    /// `MessageData.isLinterMessage`.
    pub fn is_linter_message(msg: lean_types::lean::message::MessageData) -> bool {
        super::is_linter_message(&msg)
    }
}

lean_obj::global! {
    /// `envLinterSnapshotExt : MapDeclarationExtension EnvLinterSnapshot` (registered at startup).
    pub static ENV_LINTER_SNAPSHOT_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::Obj> =
        "l_Lean_Linter_envLinterSnapshotExt";
}

/// `getEnvLinterSnapshotEntry? env declName optName` (src/Lean/Linter/Init.lean):
/// `envLinterSnapshotExt.find? env declName >>= (·.find? optName)` (`find?`'s defaults:
/// `asyncMode := ext.toEnvExtension.asyncMode`, `level := .exported`).
pub fn get_env_linter_snapshot_entry_q(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: Name,
    opt_name: &Name,
) -> lean_types::Option<lean_types::Boxed<bool>> {
    use lean_containers::name::quick_cmp;
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = ENV_LINTER_SNAPSHOT_EXT.get();
    let mode = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(
        ext.as_obj(),
    )
    .to_env_extension()
    .async_mode()
    .clone();
    // `Inhabited EnvLinterSnapshot` (`NameMap Bool`): `{}`
    let inst = Inhabited::mk(lean_obj::Obj::boxed(1));
    let snap = lean_calls::lean::env_extension::find_q(inst, ext, env, decl_name, &mode, 0);
    let Some(snap) = snap.get() else {
        return lean_types::Option::none();
    };
    let map = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_types::Boxed<bool>>::from_obj(snap.clone());
    match map.get(quick_cmp, opt_name) {
        Some(b) => lean_types::Option::some(b.clone()),
        None => lean_types::Option::none(),
    }
}
