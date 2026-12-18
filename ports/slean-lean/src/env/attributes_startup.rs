//! Startup code of `Lean.Attributes` (Lean v4.37.0's `src/Lean/Attributes.lean`, Copyright
//! Microsoft Corporation, Apache 2.0): `attributeMapRef`, `automationAttrsRef`,
//! `attributeImplBuilderTableRef` and `attributeExtension`, as their `initFn`s and lambdas. The extension descriptor's closures are
//! paps of exported symbols, laid out as the compiled `initFn._closed_N` terms are.

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::prelude::*;

lean_obj::import! {
    pap fn mk_initial_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed" / 1;
    pap fn add_imported_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed" / 3;
    pap fn add_attr_entry_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_addAttrEntry" / 2;
    pap fn export_entries_ex_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed" / 2;
    pap fn stats_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_" / 1;
    pap fn export_entries_pap() -> lean_obj::closure::Closure =
        "l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_" / 1;
}

fn mk_ref(v: Obj) -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(v).as_obj().clone())
}

/// Attributes.lean:66, `builtin_initialize attributeMapRef : IO.Ref (Std.HashMap Name
/// AttributeImpl) ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._@.Lean.Attributes.285812513._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_attribute_map_ref() -> Result<Obj, IoError> {
    mk_ref(slean_rt::containers::hash_map::raw::empty(8))
}

/// `builtin_initialize automationAttrsRef : IO.Ref (NameMap ((Name → Bool) → Name → Syntax →
/// CoreM Bool)) ← IO.mkRef {}`: its `initFn` (`{}` the empty `NameMap`, a tree map's leaf).
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._@.Lean.Attributes.2586810433._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_automation_attrs_ref() -> Result<Obj, IoError> {
    mk_ref(Obj::boxed(1))
}

/// Attributes.lean:420, `builtin_initialize attributeImplBuilderTableRef : IO.Ref
/// AttributeImplBuilderTable ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._@.Lean.Attributes.2990505691._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_attribute_impl_builder_table_ref() -> Result<Obj, IoError> {
    mk_ref(slean_rt::containers::hash_map::raw::empty(8))
}

/// Attributes.lean:475, `builtin_initialize attributeExtension : AttributeExtension ←
/// registerPersistentEnvExtension { mkInitial := AttributeExtension.mkInitial, addImportedFn :=
/// AttributeExtension.addImported, addEntryFn := addAttrEntry, exportEntriesFn := …, statsFn := … }`
/// (`name := decl_name%`, `asyncMode := .mainOnly`, `exportEntriesFnEx` the default over
/// `exportEntriesFn`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._@.Lean.Attributes.3560353829._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_attribute_extension() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{
        AsyncMode, PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    };
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "attributeExtension",
        ]))
        .into_inner(),
        mk_initial_pap().into_obj(),
        add_imported_pap().into_obj(),
        add_attr_entry_pap().into_obj(),
        export_entries_ex_pap().into_obj(),
        stats_pap().into_obj(),
        AsyncMode::from_obj(Obj::boxed(2)),
        lean_types::Option::none(),
        false,
        false,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_pap().into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
        d,
    )
    .map(Value::into_obj)
}

/// `AttributeExtension.mkInitial` (Attributes.lean:445): `{ map := ← attributeMapRef.get }`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.AttributeExtension.mkInitial",
    io,
    boxed
)]
pub fn attribute_extension_mk_initial() -> Result<Obj, IoError> {
    let r = crate::lean_globals::lean::attributes::ATTRIBUTE_MAP_REF
        .get()
        .clone();
    let map = lean_obj::monad::LeanRef::<Obj>::new(r)
        .expect("attributeMapRef: an IO.Ref")
        .get();
    Ok(Obj::new_ctor(0, [Obj::boxed(0), map], 0).finish())
}

/// The state's new entries, oldest first (`s.newEntries.reverse.toArray`).
fn new_entries_array(s: &Obj) -> Obj {
    let entries: Vec<Obj> =
        lean_types::List::<Obj>::cast_ref(s.ctor().expect("an AttributeExtensionState").field(0))
            .iter()
            .cloned()
            .collect();
    LArray::from_vec(entries.into_iter().rev().collect()).into_obj()
}

/// `attributeExtension`'s `exportEntriesFnEx` (`_lam_0`, the default over `exportEntriesFn`): the
/// same entries at every level.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._lam_0._@.Lean.Attributes.3560353829._hygCtx._hyg.2",
    boxed
)]
pub fn attribute_extension_export_entries_ex(_env: &Obj, s: Obj) -> Obj {
    let es = new_entries_array(&s);
    Obj::new_ctor(0, [es.clone(), es.clone(), es], 0).finish()
}

/// `attributeExtension`'s `statsFn` (`_lam_1`): `format "number of local entries: " ++ format
/// s.newEntries.length`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._lam_1._@.Lean.Attributes.3560353829._hygCtx._hyg.2"
)]
pub fn attribute_extension_stats(s: Obj) -> Obj {
    let n =
        lean_types::List::<Obj>::cast_ref(s.ctor().expect("an AttributeExtensionState").field(0))
            .iter()
            .count();
    let text = |t: String| Obj::new_ctor(3, [LString::new(&t).into_obj()], 0).finish();
    Obj::new_ctor(
        5,
        [
            text("number of local entries: ".to_string()),
            text(n.to_string()),
        ],
        0,
    )
    .finish()
}

/// `attributeExtension`'s `exportEntriesFn` (`_lam_2`): `s.newEntries.reverse.toArray`.
#[lean_obj::lean_export(
    "_private.Lean.Attributes.0.Lean.initFn._lam_2._@.Lean.Attributes.3560353829._hygCtx._hyg.2"
)]
pub fn attribute_extension_export_entries(s: Obj) -> Obj {
    new_entries_array(&s)
}
