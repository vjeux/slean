//! `Lean.ReducibilityAttrs`' `builtin_initialize` blocks (src/Lean/ReducibilityAttrs.lean,
//! Copyright Microsoft Corporation, Apache 2.0): the `reducibilityCoreExt` and
//! `reducibilityExtraExt` extensions and the five reducibility attributes, as their `initFn`s and
//! lambdas. Every closure they store is a partial application of an exported symbol, so the
//! startup image can hold it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
use lean_types::lean::reducibility_attrs::ReducibilityStatus;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{SMapExt, TreeMapExt};

type CoreResult<T> = Result<T, lean_types::lean::exception::Exception>;

fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

fn name(parts: &[&str]) -> Name {
    shared(crate::core::rt::names::name(parts))
}

/// `decl_name%` of the `initFn` whose hygiene context is `ctx`.
fn init_fn_name(ctx: u64) -> Name {
    shared(crate::core::rt::names::hygienic_private_name(
        &["Lean", "ReducibilityAttrs"],
        &["Lean", "initFn"],
        ctx,
        2,
    ))
}

lean_obj::import! {
    // reducibilityCoreExt (599401733)
    pap fn rce_add_entry_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__0_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2_" / 2;
    pap fn rce_export_entries_ex_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__1_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2____boxed" / 2;
    pap fn rce_stats_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__2_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2_" / 1;
    pap fn rce_replay_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__3_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2____boxed" / 4;
    pap fn rce_export_entries_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__4_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2____boxed" / 1;
    pap fn rce_mk_initial_pap(init: Obj) -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__5_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2____boxed" / 2;
    pap fn rce_add_imported_pap(init: Obj) -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__6_00___x40_Lean_ReducibilityAttrs_599401733____hygCtx___hyg_2____boxed" / 4;
    // `finalizeImport := fun d => d.switch`: `SMap.switch` itself (its `_redArg`, which the
    // compiled code specializes)
    pap fn rxe_switch_pap() -> Closure = "l_Lean_SMap_switch___redArg" / 1;
    // the attributes: `addAttr status`, and every attribute's default `erase` (562565324's)
    pap fn add_attr_pap(status: Obj) -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_addAttr___boxed" / 7;
    pap fn attr_erase_pap(attr: Obj) -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__0_00___x40_Lean_ReducibilityAttrs_562565324____hygCtx___hyg_2____boxed" / 5;
}

lean_obj::import! {
    // reducibilityExtraExt (3383261721)
    pap fn rxe_entry_decl_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__0_00___x40_Lean_ReducibilityAttrs_3383261721____hygCtx___hyg_2____boxed" / 1;
    pap fn rxe_export_entry_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__1_00___x40_Lean_ReducibilityAttrs_3383261721____hygCtx___hyg_2____boxed" / 2;
    pap fn rxe_add_entry_pap() -> Closure =
        "l___private_Lean_ReducibilityAttrs_0__Lean_initFn___lam__2_00___x40_Lean_ReducibilityAttrs_3383261721____hygCtx___hyg_2_" / 2;
}

// ----- reducibilityCoreExt -----

type CoreState = TreeMap<Name, Obj>;

/// `{}`: the core extension's initial and imported state.
static CORE_EMPTY: LeanLazy<Obj> = LeanLazy::new(|| shared(CoreState::empty().into_obj()));

/// `builtin_initialize reducibilityCoreExt : PersistentEnvExtension … ←
/// registerPersistentEnvExtension { name := `reducibilityCore, logWrites := true, asyncMode :=
/// .async .mainEnv, replay? := some …, … }`: its `initFn` (up to v4.35 `.async .asyncEnv`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reducibility_core_ext() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _, PersistentEnvExtensionDescrCore,
        PersistentEnvExtensionDescrCoreApi as _,
    };
    let init = CORE_EMPTY.get().clone();
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        name(&["reducibilityCore"]),
        shared(rce_mk_initial_pap(init.clone())).into_obj(),
        shared(rce_add_imported_pap(init.clone())).into_obj(),
        shared(rce_add_entry_pap()).into_obj(),
        shared(rce_export_entries_ex_pap()).into_obj(),
        shared(rce_stats_pap()).into_obj(),
        // v4.36 keeps the state on the main environment; up to v4.35 on the asynchronous one.
        shared(AsyncMode::r#async(
            lean_types::lean::environment::AsyncBranch::MainEnv,
        )),
        lean_types::Option::some(shared(rce_replay_pap()).into_obj()),
        false,
        true,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        shared(rce_export_entries_pap()).into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(init),
        shared(descr),
    )
    .map(|e| e.into_obj())
}

/// `addEntryFn := fun s p => s.insert p.1 p.2` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_0._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2"
)]
pub fn rce_add_entry_l(s: Obj, p: Obj) -> Obj {
    let p = Prod::<Name, Obj>::from_obj(p);
    CoreState::from_obj(s)
        .insert(quick_cmp, p.fst().clone(), p.snd().clone())
        .into_obj()
}

/// `exportEntriesFn s` (`_lam_4`): the entries in `Name.quickLt` order (the map's own order,
/// `qsort` of its fold).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_4._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    boxed
)]
pub fn rce_export_entries_l(s: &Obj) -> Obj {
    let es = CoreState::cast_ref(s).foldl(Vec::new(), |mut a, k, v| {
        a.push(Prod::<Name, Obj>::new(k.clone(), v.clone()).into_obj());
        a
    });
    sorted_by_name(es).into_obj()
}

/// `exportEntriesFnEx` (`_lam_1`): `exportEntriesFn s` at every level.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_1._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    boxed
)]
pub fn rce_export_entries_ex_l(_env: &Obj, s: &Obj) -> Obj {
    let es = rce_export_entries_l(s);
    OLeanEntries::<Obj>::mk(es.clone(), es.clone(), es).into_obj()
}

/// `statsFn := fun s => "reducibility attribute core extension" ++ Format.line ++ "number of
/// local entries: " ++ format s.size` (`_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_2._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2"
)]
pub fn rce_stats_l(s: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    static PREFIX: LeanLazy<Format> = LeanLazy::new(|| {
        shared(Format::append(
            Format::append(
                Format::text(LString::new("reducibility attribute core extension")),
                Format::line(),
            ),
            Format::text(LString::new("number of local entries: ")),
        ))
    });
    let n = CoreState::cast_ref(&s).size();
    Format::append(
        PREFIX.get().clone(),
        Format::text(LString::new(&n.to_string())),
    )
    .into_obj()
}

/// `replay? := some fun _ newState newItems otherState => newItems.foldl (init := otherState) fun
/// s k => if let some v := newState.find? k then s.insert k v else s` (`_lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_3._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    boxed
)]
pub fn rce_replay_l(_old: &Obj, new_state: &Obj, new_items: Obj, other: Obj) -> Obj {
    let new_state = CoreState::cast_ref(new_state);
    let mut s = CoreState::from_obj(other);
    for k in lean_types::containers::List::<Name>::from_obj(new_items).iter() {
        if let Some(v) = new_state.get(quick_cmp, k) {
            s = s.insert(quick_cmp, k.clone(), v.clone());
        }
    }
    s.into_obj()
}

/// `mkInitial := pure {}` (`_lam_5`, given `{}`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_5._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rce_mk_initial_l(init: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

/// `addImportedFn := fun _ _ => pure {}` (`_lam_6`, given `{}`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_6._@.Lean.ReducibilityAttrs.599401733._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rce_add_imported_l(init: Obj, _imported: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

/// `es` sorted by `Name.quickLt` on their first components (`Array.qsort`: the keys are distinct,
/// so every sort gives its result).
fn sorted_by_name(mut es: Vec<Obj>) -> LArray<Obj> {
    es.sort_by(|a, b| {
        quick_cmp(
            Prod::<Name, Obj>::cast_ref(a).fst(),
            Prod::<Name, Obj>::cast_ref(b).fst(),
        )
    });
    LArray::from_vec(es)
}

// ----- reducibilityExtraExt -----

/// `builtin_initialize reducibilityExtraExt : SimpleScopedEnvExtension … ←
/// registerSimpleScopedEnvExtension { name := `reducibilityExtra, logWrites := true, entryDecl? :=
/// some (·.1), initial := {}, addEntry, finalizeImport := fun d => d.switch }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.3383261721._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reducibility_extra_ext() -> Result<Obj, IoError> {
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        name(&["reducibilityExtra"]),
        shared(rxe_add_entry_pap()).into_obj(),
        shared(SMap::<Name, Obj>::empty().into_obj()),
        shared(rxe_switch_pap()).into_obj(),
        shared(rxe_export_entry_pap()).into_obj(),
        false,
        true,
        lean_types::Option::some(shared(rxe_entry_decl_pap()).into_obj()),
    );
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(shared(descr))
}

/// `entryDecl? := some (·.1)` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_0._@.Lean.ReducibilityAttrs.3383261721._hygCtx._hyg.2",
    boxed
)]
pub fn rxe_entry_decl_l(p: &Obj) -> Obj {
    Prod::<Name, Obj>::cast_ref(p).fst().clone().into_obj()
}

/// `exportEntry?`'s default (`_lam_1`): `fun _ a => .uniform (some a)`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_1._@.Lean.ReducibilityAttrs.3383261721._hygCtx._hyg.2",
    boxed
)]
pub fn rxe_export_entry_l(_env: &Obj, a: Obj) -> Obj {
    let some = lean_types::Option::<Obj>::some(a);
    OLeanEntries::<lean_types::Option<Obj>>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `addEntry := fun d (declName, status) => d.insert declName status` (`_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_2._@.Lean.ReducibilityAttrs.3383261721._hygCtx._hyg.2"
)]
pub fn rxe_add_entry_l(d: Obj, p: Obj) -> Obj {
    let p = Prod::<Name, Obj>::from_obj(p);
    SMap::<Name, Obj>::from_obj(d)
        .insert(p.fst().clone(), p.snd().clone())
        .into_obj()
}

// ----- the attributes -----

/// `registerBuiltinAttribute { ref := decl_name%, name, descr, add := addAttr status,
/// applicationTime := .afterTypeChecking }`.
fn register_attr(
    ctx: u64,
    attr: &str,
    descr: &str,
    status: ReducibilityStatus,
) -> Result<(), IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let attr = name(&[attr]);
    let core = AttributeImplCore::mk(
        init_fn_name(ctx),
        attr.clone(),
        LString::new(descr),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let add = add_attr_pap(lean_obj::Obj::boxed(status as usize));
    let erase = attr_erase_pap(attr.into_obj());
    let r#impl = AttributeImpl::mk(core, add.into_obj(), erase.into_obj());
    crate::env::attributes::register_builtin_attribute(shared(r#impl)).map(drop)
}

/// Every reducibility attribute's default `erase` (`_lam_0` of `irreducible`'s `initFn`, given
/// the attribute's name): ``throwError m!"Attribute `[{name}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._lam_0._@.Lean.ReducibilityAttrs.562565324._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn attr_erase_l(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    crate::env::attributes::throw_cannot_be_erased(m, &Name::from_obj(attr))
}

/// `builtin_initialize registerBuiltinAttribute { name := `irreducible, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.562565324._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_irreducible_attr() -> Result<(), IoError> {
    register_attr(
        562565324,
        "irreducible",
        "irreducible declaration",
        ReducibilityStatus::Irreducible,
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `reducible, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.4118757939._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reducible_attr() -> Result<(), IoError> {
    register_attr(
        4118757939,
        "reducible",
        "reducible declaration",
        ReducibilityStatus::Reducible,
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `semireducible, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.2994861043._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_semireducible_attr() -> Result<(), IoError> {
    register_attr(
        2994861043,
        "semireducible",
        "semireducible declaration",
        ReducibilityStatus::Semireducible,
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `implicit_reducible, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.82891871._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_implicit_reducible_attr() -> Result<(), IoError> {
    register_attr(
        82891871,
        "implicit_reducible",
        "implicit reducible declaration",
        ReducibilityStatus::ImplicitReducible,
    )
}

/// `builtin_initialize registerBuiltinAttribute { name := `instance_reducible, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.2104212786._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_instance_reducible_attr() -> Result<(), IoError> {
    register_attr(
        2104212786,
        "instance_reducible",
        "instance reducible declaration",
        ReducibilityStatus::InstanceReducible,
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "reducibility_attrs_startup/derived.rs"]
pub mod derived;
