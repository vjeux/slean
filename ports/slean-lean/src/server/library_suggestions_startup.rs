//! Startup code of `Lean.LibrarySuggestions.Basic` (Lean v4.37.0's
//! `src/Lean/LibrarySuggestions/Basic.lean`, Copyright Lean FRO, Apache 2.0): the deny-list
//! extensions, `librarySuggestionsExt` and `librarySuggestionsAttr`, as their `initFn`s and
//! lambdas. The descriptors' closures are paps of the lambdas' exported symbols (no Rust closure
//! reaches an environment extension), laid out as the compiled `initFn._closed_N` terms are.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_base::names::NameLit;

type CoreResult<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    lean_obj::Shared::new(crate::core::rt::names::name(parts)).into_inner()
}

/// `_private.<module>.0.<decl>`: the name of a declaration a `module` file does not make public
/// (what `decl_name%` gives a private `builtin_initialize`).
fn private_name(module: &[&str], decl: &[&str]) -> Name {
    let mut n = crate::core::rt::names::name(&[&["_private"], module].concat());
    n = Name::num(n, lean_obj::Nat::small(0));
    for p in decl {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    lean_obj::Shared::new(n).into_inner()
}

lean_obj::import! {
    // moduleDenyListExt's (shared by nameDenyListExt)
    pap fn deny_add_entry_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__0_00___x40_Lean_LibrarySuggestions_Basic_2108197918____hygCtx___hyg_2_" / 2;
    pap fn deny_to_array_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__1_00___x40_Lean_LibrarySuggestions_Basic_2108197918____hygCtx___hyg_2_" / 1;
    pap fn deny_add_imported_pap(init: Obj) -> Closure =
        "l_Lean_mkStateFromImportedEntries___at___00__private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn_00___x40_Lean_LibrarySuggestions_Basic_2108197918____hygCtx___hyg_2__spec__0___boxed" / 2;
    // typePrefixDenyListExt's (its toArrayFn shared by librarySuggestionsExt)
    pap fn prefix_add_entry_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__0_00___x40_Lean_LibrarySuggestions_Basic_3406067637____hygCtx___hyg_2_" / 2;
    pap fn prefix_to_array_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__1_00___x40_Lean_LibrarySuggestions_Basic_3406067637____hygCtx___hyg_2_" / 1;
    pap fn prefix_add_imported_pap(init: Obj) -> Closure =
        "l_Lean_mkStateFromImportedEntries___at___00__private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn_00___x40_Lean_LibrarySuggestions_Basic_3406067637____hygCtx___hyg_2__spec__0___boxed" / 2;
    // librarySuggestionsExt's
    pap fn selector_add_entry_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__0_00___x40_Lean_LibrarySuggestions_Basic_2654663577____hygCtx___hyg_2____boxed" / 2;
    pap fn selector_add_imported_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__1_00___x40_Lean_LibrarySuggestions_Basic_2654663577____hygCtx___hyg_2____boxed" / 1;
    // librarySuggestionsAttr's validate
    pap fn attr_validate_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_Basic_0__Lean_LibrarySuggestions_initFn___lam__1_00___x40_Lean_LibrarySuggestions_Basic_3716816319____hygCtx___hyg_2____boxed" / 4;
}

/// A `List` of the values, in order.
fn list(xs: Vec<Obj>) -> Obj {
    xs.into_iter().rev().fold(Obj::boxed(0), |tl, hd| {
        Obj::new_ctor(1, [hd, tl], 0).finish()
    })
}

/// `registerSimplePersistentEnvExtension { name, addEntryFn, addImportedFn, toArrayFn }` with the
/// descriptor's other defaults (`exportEntriesFnEx? := none`, `asyncMode := .mainOnly`,
/// `replay? := none`, `logWrites := false`) and the state's `Inhabited` default.
fn register_simple(
    ext_name: Name,
    add_entry: Closure,
    add_imported: Closure,
    to_array: Closure,
    inhabited: Obj,
) -> Result<Obj, IoError> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        ext_name,
        add_entry.into_obj(),
        add_imported.into_obj(),
        to_array.into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(inhabited);
    ::lean_obj::retype_result(
        crate::env::env_extension::register_simple_persistent_env_extension(&inhabited, descr),
    )
}

/// The deny lists' imported defaults: `["Lake", "Lean", "Internal", "Tactic"]`.
fn default_denied_components() -> Obj {
    list(
        ["Lake", "Lean", "Internal", "Tactic"]
            .iter()
            .map(|s| LString::new(s).into_obj())
            .collect(),
    )
}

/// Basic.lean:400, `builtin_initialize moduleDenyListExt : SimplePersistentEnvExtension String
/// (List String) ← registerSimplePersistentEnvExtension { addEntryFn := (·.cons), addImportedFn :=
/// mkStateFromImportedEntries (·.cons) ["Lake", "Lean", "Internal", "Tactic"] }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.2108197918._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_module_deny_list_ext() -> Result<Obj, IoError> {
    register_simple(
        name(&["Lean", "LibrarySuggestions", "moduleDenyListExt"]),
        deny_add_entry_pap(),
        deny_add_imported_pap(default_denied_components()),
        deny_to_array_pap(),
        Obj::boxed(0),
    )
}

/// Basic.lean:411, `builtin_initialize nameDenyListExt` (the same descriptor as
/// `moduleDenyListExt`'s, under its own name): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.611429871._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_name_deny_list_ext() -> Result<Obj, IoError> {
    register_simple(
        name(&["Lean", "LibrarySuggestions", "nameDenyListExt"]),
        deny_add_entry_pap(),
        deny_add_imported_pap(default_denied_components()),
        deny_to_array_pap(),
        Obj::boxed(0),
    )
}

/// Basic.lean:422, `builtin_initialize typePrefixDenyListExt : SimplePersistentEnvExtension Name
/// (List Name) ← … mkStateFromImportedEntries (·.cons) [`Lake, `Lean]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.3406067637._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_type_prefix_deny_list_ext() -> Result<Obj, IoError> {
    let init = list(vec![name(&["Lake"]).into_obj(), name(&["Lean"]).into_obj()]);
    register_simple(
        name(&["Lean", "LibrarySuggestions", "typePrefixDenyListExt"]),
        prefix_add_entry_pap(),
        prefix_add_imported_pap(init),
        prefix_to_array_pap(),
        Obj::boxed(0),
    )
}

/// Basic.lean:484, `builtin_initialize librarySuggestionsExt : SimplePersistentEnvExtension Name
/// (Option Name) ← registerSimplePersistentEnvExtension { addEntryFn := fun _ name => some name,
/// addImportedFn := … }` (its default `toArrayFn` the compiler shares with
/// `typePrefixDenyListExt`'s): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.2654663577._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_library_suggestions_ext() -> Result<Obj, IoError> {
    register_simple(
        name(&["Lean", "LibrarySuggestions", "librarySuggestionsExt"]),
        selector_add_entry_pap(),
        selector_add_imported_pap(),
        prefix_to_array_pap(),
        Obj::boxed(0),
    )
}

/// Basic.lean:494, `builtin_initialize librarySuggestionsAttr : TagAttribute ←
/// registerTagAttribute `library_suggestions "library suggestions selector" fun declName => …`
/// (`ref := decl_name%`, `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.3716816319._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_library_suggestions_attr() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::attributes::register_tag_attribute(
        name(&["library_suggestions"]),
        lean_obj::Shared::new(LString::new("library suggestions selector")).into_inner(),
        attr_validate_pap().into_obj(),
        name(&["Lean", "LibrarySuggestions", "librarySuggestionsAttr"]),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        AsyncMode::main_only(),
        false,
    )
    .map(Value::into_obj)
}

// ----- the lambdas -----

/// The deny lists' `addEntryFn` (`(·.cons)`, `_lam_0`): `head :: s`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_0._@.Lean.LibrarySuggestions.Basic.2108197918._hygCtx._hyg.2"
)]
pub fn deny_add_entry(s: Obj, head: Obj) -> Obj {
    Obj::new_ctor(1, [head, s], 0).finish()
}

/// The deny lists' `toArrayFn` (`fun es => es.toArray`, `_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_1._@.Lean.LibrarySuggestions.Basic.2108197918._hygCtx._hyg.2"
)]
pub fn deny_to_array(es: Obj) -> Obj {
    let xs: Vec<Obj> = lean_types::List::<Obj>::from_obj(es)
        .iter()
        .cloned()
        .collect();
    LArray::from_vec(xs).into_obj()
}

/// `mkStateFromImportedEntries (·.cons) init as`: every imported entry consed onto `init`, module
/// by module, in order.
fn cons_imported(init: Obj, entries: &Obj) -> Obj {
    let mut r = init;
    for es in LArray::<Obj>::cast_ref(entries).iter() {
        for e in LArray::<Obj>::cast_ref(es).iter() {
            r = Obj::new_ctor(1, [e.clone(), r], 0).finish();
        }
    }
    r
}

/// `moduleDenyListExt`'s `addImportedFn` (`mkStateFromImportedEntries`'s specialization).
#[lean_obj::lean_export(
    "Lean.mkStateFromImportedEntries._at_._private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.2108197918._hygCtx._hyg.2.spec_0",
    boxed
)]
pub fn deny_add_imported(init: Obj, entries: &Obj) -> Obj {
    cons_imported(init, entries)
}

/// `typePrefixDenyListExt`'s `addEntryFn` (`(·.cons)`, `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_0._@.Lean.LibrarySuggestions.Basic.3406067637._hygCtx._hyg.2"
)]
pub fn prefix_add_entry(s: Obj, head: Obj) -> Obj {
    Obj::new_ctor(1, [head, s], 0).finish()
}

/// `typePrefixDenyListExt`'s `toArrayFn` (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_1._@.Lean.LibrarySuggestions.Basic.3406067637._hygCtx._hyg.2"
)]
pub fn prefix_to_array(es: Obj) -> Obj {
    let xs: Vec<Obj> = lean_types::List::<Obj>::from_obj(es)
        .iter()
        .cloned()
        .collect();
    LArray::from_vec(xs).into_obj()
}

/// `typePrefixDenyListExt`'s `addImportedFn` (`mkStateFromImportedEntries`'s specialization).
#[lean_obj::lean_export(
    "Lean.mkStateFromImportedEntries._at_._private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.Basic.3406067637._hygCtx._hyg.2.spec_0",
    boxed
)]
pub fn prefix_add_imported(init: Obj, entries: &Obj) -> Obj {
    cons_imported(init, entries)
}

/// `librarySuggestionsExt`'s `addEntryFn` (`fun _ name => some name`, `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_0._@.Lean.LibrarySuggestions.Basic.2654663577._hygCtx._hyg.2",
    boxed
)]
pub fn selector_add_entry(_s: &Obj, name: Obj) -> Obj {
    Obj::new_ctor(1, [name], 0).finish()
}

/// `librarySuggestionsExt`'s `addImportedFn` (`_lam_1`): the last selector name of the imported
/// modules, `none` when there is none.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_1._@.Lean.LibrarySuggestions.Basic.2654663577._hygCtx._hyg.2",
    boxed
)]
pub fn selector_add_imported(entries: &Obj) -> Obj {
    let mut last: Option<Obj> = None;
    for es in LArray::<Obj>::cast_ref(entries).iter() {
        if let Some(n) = LArray::<Obj>::cast_ref(es).iter().last() {
            last = Some(n.clone());
        }
    }
    match last {
        Some(n) => Obj::new_ctor(1, [n], 0).finish(),
        None => Obj::boxed(0),
    }
}

/// `librarySuggestionsAttr`'s `validate declName` (`_lam_1`): the declaration must have type
/// `Selector`; it is then recorded in `librarySuggestionsExt`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.Basic.0.Lean.LibrarySuggestions.initFn._lam_1._@.Lean.LibrarySuggestions.Basic.3716816319._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_validate(m: &mut CoreM<'_>, decl_name: Obj) -> CoreResult<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    let decl_name = Name::from_obj(decl_name);
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let selector = lean_types::lean::expr::Expr::r#const(
        name(&["Lean", "LibrarySuggestions", "Selector"]),
        lean_types::List::from_vec(Vec::new()),
    );
    if !slean_leanobj::expr_eq::expr_eqv(
        &crate::data::vocab::declaration::ci_type(&info),
        &selector,
    ) {
        let msg = crate::m!(
            "declaration '",
            crate::data::vocab::message::message_of_name(decl_name.clone()),
            "' must have type `Selector`"
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    let ext = crate::lean_globals::lean::library_suggestions::basic::LIBRARY_SUGGESTIONS_EXT
        .get()
        .clone();
    m.modify_env(|env| add_entry(ext, env, &decl_name));
    Ok(Obj::boxed(0))
}

/// `ext.addEntry env declName` for a `SimplePersistentEnvExtension` (its own async mode, no
/// async declaration).
fn add_entry(
    ext: Obj,
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext);
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::environment::add_entry(
        ext,
        env,
        decl_name.clone().into_obj(),
        &mode,
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}

// ----- Lean.LibrarySuggestions.SineQuaNon (src/Lean/LibrarySuggestions/SineQuaNon.lean) -----

lean_obj::import! {
    pap fn name_set_insert_pap() -> Closure = "l_Lean_NameSet_insert" / 2;
    pap fn trigger_to_array_pap() -> Closure =
        "l___private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_initFn___lam__0_00___x40_Lean_LibrarySuggestions_SineQuaNon_830398421____hygCtx___hyg_2_" / 1;
    pap fn trigger_add_imported_pap(init: Obj) -> Closure =
        "l_Lean_mkStateFromImportedEntries___at___00__private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_initFn_00___x40_Lean_LibrarySuggestions_SineQuaNon_830398421____hygCtx___hyg_2__spec__0___boxed" / 2;
}

/// SineQuaNon.lean:28, `builtin_initialize registerTraceClass `sineQuaNon`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.initFn._@.Lean.LibrarySuggestions.SineQuaNon.4180265299._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_sine_qua_non() -> Result<Obj, IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("sineQuaNon"), false)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "LibrarySuggestions", "SineQuaNon"],
            &["Lean", "LibrarySuggestions", "SineQuaNon", "initFn"],
            4180265299,
            2,
        ),
    )
}

/// `Lean.NameSet` (`Std.TreeSet Name Name.quickCmp`).
type NameSetT = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

/// `NameSet.ofList l` (`l.foldl (·.insert ·) {}`).
fn name_set_of_list(names: &[NameLit]) -> NameSetT {
    names.iter().fold(
        <NameSetT as slean_rt::containers::TreeSetExt<Name>>::empty(),
        |s, n| crate::data::data::name_map::basic::name_set_insert(s, crate::data::names::of(*n)),
    )
}

/// SineQuaNon.lean:35, `builtin_initialize triggerDenyListExt : SimplePersistentEnvExtension Name
/// NameSet ← registerSimplePersistentEnvExtension { addEntryFn := (·.insert), addImportedFn :=
/// mkStateFromImportedEntries (·.insert) (NameSet.ofList [`Eq, …]) }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.initFn._@.Lean.LibrarySuggestions.SineQuaNon.830398421._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_trigger_deny_list_ext() -> Result<Obj, IoError> {
    let init = name_set_of_list(&[
        name!("Eq"),
        name!("BEq"),
        name!("BEq.beq"),
        name!("LE.le"),
        name!("LT.lt"),
        name!("GE.ge"),
        name!("GT.gt"),
        name!("Bool.not"),
        name!("Bool.and"),
        name!("Bool.or"),
        name!("Bool.xor"),
        name!("Bool.true"),
        name!("Bool.false"),
        name!("Not"),
        name!("And"),
        name!("Or"),
        name!("Xor"),
        name!("ite"),
        name!("dite"),
        name!("Exists"),
        name!("OfNat"),
        name!("OfNat.ofNat"),
        name!("SizeOf"),
        name!("SizeOf.sizeOf"),
    ]);
    register_simple(
        // private in its `module` file: its extension's name keeps the prefix
        private_name(
            &["Lean", "LibrarySuggestions", "SineQuaNon"],
            &[
                "Lean",
                "LibrarySuggestions",
                "SineQuaNon",
                "triggerDenyListExt",
            ],
        ),
        name_set_insert_pap(),
        trigger_add_imported_pap(init.into_obj()),
        trigger_to_array_pap(),
        <NameSetT as slean_rt::containers::TreeSetExt<Name>>::empty().into_obj(),
    )
}

/// SineQuaNon.lean:98, `builtin_initialize sineQuaNonTriggersRef : SharedCache … ← IO.mkRef none`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.initFn._@.Lean.LibrarySuggestions.SineQuaNon.2990577130._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sine_qua_non_triggers_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(0))
        .as_obj()
        .clone())
}

/// `triggerDenyListExt`'s `toArrayFn` (`fun es => es.toArray`, `_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.initFn._lam_0._@.Lean.LibrarySuggestions.SineQuaNon.830398421._hygCtx._hyg.2"
)]
pub fn trigger_to_array(es: Obj) -> Obj {
    let xs: Vec<Obj> = lean_types::List::<Obj>::from_obj(es)
        .iter()
        .cloned()
        .collect();
    LArray::from_vec(xs).into_obj()
}

/// `triggerDenyListExt`'s `addImportedFn` (`mkStateFromImportedEntries (·.insert)`'s
/// specialization): every imported trigger inserted into `init`, module by module.
#[lean_obj::lean_export(
    "Lean.mkStateFromImportedEntries._at_._private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.initFn._@.Lean.LibrarySuggestions.SineQuaNon.830398421._hygCtx._hyg.2.spec_0",
    boxed
)]
pub fn trigger_add_imported(init: Obj, entries: &Obj) -> Obj {
    let mut s = NameSetT::from_obj(init);
    for es in LArray::<Obj>::cast_ref(entries).iter() {
        for e in LArray::<Obj>::cast_ref(es).iter() {
            s = crate::data::data::name_map::basic::name_set_insert(s, Name::from_obj(e.clone()));
        }
    }
    s.into_obj()
}
