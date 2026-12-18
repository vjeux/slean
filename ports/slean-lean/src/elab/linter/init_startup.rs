//! Startup code of `Lean.Linter.Init` (`src/Lean/Linter/Init.lean`): its
//! `register_builtin_option`s' `initFn`s and `builtinLinterSetsRef`'s. Ported by compiler-ir for
//! elaborator core (the coordinator's startup work).

use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
crate::builtin_options! {
    namespace "Lean.Linter";
    #[lean_obj::lean_export("_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.3413348210._hygCtx._hyg.4", io, boxed)] init_fn_linter_all = "linter.all": Bool = false, "enable all linters";
    #[lean_obj::lean_export("_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.3810413623._hygCtx._hyg.4", io, boxed)] init_fn_linter_extra = "linter.extra": Bool = false,
        "enables the set of extra linters — linters that are turned off by default and only available via `lake lint`. An extra linter early-returns unless this option is true.";
    #[lean_obj::lean_export("_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.1194077636._hygCtx._hyg.4", io, boxed)] init_fn_linter_core_internal = "linter.coreInternal": Bool = false,
        "enables the set of core-internal linters — linters that enforce conventions of the Lean repository itself and are not intended for use by non-core projects.";
}

/// `builtin_initialize builtinLinterSetsRef : IO.Ref (Array (Name × NameSet)) ← IO.mkRef #[]`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.2175836875._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_linter_sets_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// `builtin_initialize envLinterOptionsRef : IO.Ref (Array (Lean.Option Bool)) ← IO.mkRef #[]`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.677559138._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_env_linter_options_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// `builtin_initialize addBuiltinLinterSet `linter.coreInternal <| NameSet.empty |>.insert
/// `linter.coreInternal.internalModule` (src/Lean/Linter/CoreInternal.lean): its `initFn` (hash
/// 1474010344 in Lean v4.37.0), which also inserts `linter.csimpNoncomputable` and
/// `linter.redundantVisibility`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.CoreInternal.0.Lean.Linter.initFn._@.Lean.Linter.CoreInternal.1474010344._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_core_internal_linter_set() -> Result<(), lean_types::init::system::io_error::Error> {
    use slean_rt::containers::TreeSetExt as _;
    let set = lean_types::lean_std::data::tree_set::basic::TreeSet::<lean_types::init::prelude::Name>::empty()
        .insert(
            slean_rt::containers::name::quick_cmp,
            crate::core::rt::names::name(&["linter", "coreInternal", "internalModule"]),
        );
    let set = set
        .insert(
            slean_rt::containers::name::quick_cmp,
            crate::core::rt::names::name(&["linter", "csimpNoncomputable"]),
        )
        .insert(
            slean_rt::containers::name::quick_cmp,
            crate::core::rt::names::name(&["linter", "redundantVisibility"]),
        );
    crate::elab::linter::init::add_builtin_linter_set(
        lean_obj::Shared::new(crate::core::rt::names::name(&["linter", "coreInternal"]))
            .into_inner(),
        lean_obj::Shared::new(set).into_inner(),
    )
}

// ----- `linterSetsExt` and `envLinterSnapshotExt` (src/Lean/Linter/Init.lean:57, 176), ported by
// elaborator core: with them Lean.Linter.Init's computed constants are all Rust and the module
// starts up on init_steps (spec 016). Each callback is the pap of an exported lambda, as
// the compiled closed terms build them. -----

type Obj = lean_obj::Obj;
type IoError = lean_types::init::system::io_error::Error;
type LinterSets = lean_types::lean_std::data::tree_map::basic::TreeMap<
    lean_types::init::prelude::Name,
    lean_obj::LArray<lean_types::init::prelude::Name>,
>;
type NameSet =
    lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name>;
type Entry = lean_types::Prod<lean_types::init::prelude::Name, NameSet>;

/// `LinterSetsState.mk merged localEntries`.
fn linter_sets_state(merged: LinterSets, local: lean_obj::LArray<Entry>) -> Obj {
    use lean_obj::Value as _;
    Obj::new_ctor(0, [merged.into_obj(), local.into_obj()], 0).finish()
}

/// `entries.foldl (init := s) fun s (n, ms) => insertLinterSetEntry s n ms`.
fn fold_entries(s: LinterSets, entries: &lean_obj::LArray<Entry>) -> LinterSets {
    use lean_types::ProdApi as _;
    entries.iter().fold(s, |s, e| {
        crate::elab::linter::init::insert_linter_set_entry(s, e.fst(), e.snd())
    })
}

/// The builtin sets of `builtinLinterSetsRef`, folded into the empty map.
fn builtin_merged(r: &Obj) -> LinterSets {
    let entries: lean_obj::LArray<Entry> = lean_obj::Value::from_obj(
        lean_obj::monad::LeanRef::<Obj>::new(r.clone())
            .expect("builtinLinterSetsRef: an IO.Ref")
            .get(),
    );
    fold_entries(LinterSets::from_obj(Obj::boxed(1)), &entries)
}

/// `linterSetsExt`'s `addEntryFn` (`initFn._lam_0`): the entry folded into `merged` and pushed
/// onto `localEntries`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.Init.426764049._hygCtx._hyg.2"
)]
pub fn linter_sets_add_entry(st: Obj, e: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    let c = st.ctor().expect("a LinterSetsState");
    let merged = LinterSets::from_obj(c.field(0).clone());
    let local = lean_obj::LArray::<Entry>::from_obj(c.field(1).clone());
    let e = Entry::from_obj(e);
    let merged = crate::elab::linter::init::insert_linter_set_entry(merged, e.fst(), e.snd());
    linter_sets_state(merged, local.push(e))
}

/// `linterSetsExt`'s `exportEntriesFnEx` (`initFn._lam_1`, derived from `exportEntriesFn`): the
/// local entries at every `.olean` level.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_1._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    boxed
)]
pub fn linter_sets_export_entries_ex(_env: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = st.ctor().expect("a LinterSetsState").field(1).clone();
    OLeanEntries::<Obj>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `linterSetsExt`'s `statsFn` (`initFn._lam_2`): the default, `Format.nil`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_2._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    boxed
)]
pub fn linter_sets_stats(_st: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::nil().into_obj()
}

/// `linterSetsExt`'s `exportEntriesFn := fun st => st.localEntries` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_3._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    boxed
)]
pub fn linter_sets_export_entries(st: &Obj) -> Obj {
    st.ctor().expect("a LinterSetsState").field(1).clone()
}

/// `linterSetsExt`'s `mkInitial` (`initFn._lam_4`, over the borrowed `builtinLinterSetsRef`):
/// `{ merged := builtins folded, localEntries := #[] }`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_4._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn linter_sets_mk_initial(r: &Obj) -> Obj {
    let st = linter_sets_state(builtin_merged(r), lean_obj::LArray::new());
    lean_obj::closure::est_out(Ok(st))
}

/// `linterSetsExt`'s `addImportedFn` (`initFn._lam_5`): the builtins, then every imported
/// module's entries in order, folded in; no local entries.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_5._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn linter_sets_add_imported(r: &Obj, ess: &Obj, _ctx: &Obj) -> Obj {
    use lean_obj::Value as _;
    let ess = lean_obj::LArray::<lean_obj::LArray<Entry>>::cast_ref(ess);
    let merged = ess
        .iter()
        .fold(builtin_merged(r), |s, es| fold_entries(s, es));
    lean_obj::closure::est_out(Ok(linter_sets_state(merged, lean_obj::LArray::new())))
}

lean_obj::import! {
    pap fn linter_sets_add_entry_pap() -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2_" / 2;
    pap fn linter_sets_export_entries_ex_pap() -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2____boxed" / 2;
    pap fn linter_sets_stats_pap() -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2____boxed" / 1;
    pap fn linter_sets_export_entries_pap() -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2____boxed" / 1;
    pap fn linter_sets_mk_initial_pap(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__4_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2____boxed" / 2;
    pap fn linter_sets_add_imported_pap(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__5_00___x40_Lean_Linter_Init_426764049____hygCtx___hyg_2____boxed" / 4;
    pap fn env_linter_snapshot_export_pap() -> lean_obj::closure::Closure = "l___private_Lean_Linter_Init_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Init_4120500210____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize linterSetsExt : PersistentEnvExtension (Name × NameSet) (Name × NameSet)
/// LinterSetsState ← registerPersistentEnvExtension { … }` (Linter/Init.lean:57): its `initFn`,
/// the descriptor the compiled closed terms build (`asyncMode := .mainOnly`, no replay).
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.426764049._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_linter_sets_ext() -> Result<
    lean_types::lean::environment::PersistentEnvExtension<
        Entry,
        Entry,
        lean_types::lean::linter::init::LinterSetsState,
    >,
    IoError,
> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let r = crate::elab::linter::init::BUILTIN_LINTER_SETS_REF
        .get()
        .clone();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        crate::core::rt::names::name(&["Lean", "Linter", "linterSetsExt"]),
        linter_sets_mk_initial_pap(r.clone()).into_obj(),
        linter_sets_add_imported_pap(r).into_obj(),
        linter_sets_add_entry_pap().into_obj(),
        linter_sets_export_entries_ex_pap().into_obj(),
        linter_sets_stats_pap().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        linter_sets_export_entries_pap().into_obj(),
    );
    // `σ`'s default (`LinterSetsState`'s: an empty map and no entries), which `_redArg` drops.
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(linter_sets_state(
        LinterSets::from_obj(Obj::boxed(1)),
        lean_obj::LArray::new(),
    ));
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(|e| lean_obj::Value::from_obj(lean_obj::Value::into_obj(e)))
}

/// `envLinterSnapshotExt`'s `exportEntriesFn`, `mkMapDeclarationExtension`'s default
/// (Lean/EnvExtension.lean, `initFn._lam_0`): the entries of declarations the environment has,
/// exported (and to the server) only those it has when exporting. It is the same rule as
/// slean-core's `default_export`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._lam_0._@.Lean.Linter.Init.4120500210._hygCtx._hyg.2",
    boxed
)]
pub fn env_linter_snapshot_export(env: Obj, s: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    let env = LeanEnvironment::from_obj(env);
    let pairs = slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
        acc.push(lean_types::Prod::<Obj, Obj>::new(k.clone(), v.clone()).into_obj());
        acc
    });
    let pair_name = |p: &Obj| {
        lean_types::init::prelude::Name::from_obj(
            lean_types::Prod::<Obj, Obj>::cast_ref(p).fst().clone(),
        )
    };
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|p| crate::env::environment::contains(env.clone(), pair_name(p), false))
        .collect();
    let exporting = crate::env::environment::set_exporting(env, true);
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| crate::env::environment::contains(exporting.clone(), pair_name(p), false))
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(
        exported.clone(),
        exported,
        lean_obj::LArray::from_iter(all),
    )
    .into_obj()
}

/// `builtin_initialize envLinterSnapshotExt : MapDeclarationExtension EnvLinterSnapshot ←
/// mkMapDeclarationExtension `envLinterSnapshotExt (asyncMode := .sync)` (Linter/Init.lean:176):
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Init.0.Lean.Linter.initFn._@.Lean.Linter.Init.4120500210._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_env_linter_snapshot_ext()
-> Result<lean_types::lean::env_extension::MapDeclarationExtension<Obj>, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_map_declaration_extension(
        lean_obj::Shared::new(crate::core::rt::names::name(&["envLinterSnapshotExt"])).into_inner(),
        lean_obj::Shared::new(AsyncMode::sync()).into_inner(),
        false,
        lean_obj::Shared::new(env_linter_snapshot_export_pap().into_obj()).into_inner(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.instEmptyCollectionLinterSets", module = "Lean.Linter.Init")] pub c_l_lean_linter_instemptycollectionlintersets "Lean.Linter.instEmptyCollectionLinterSets" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.instEmptyCollectionLinterSets._aux_1", module = "Lean.Linter.Init")] pub c_l_lean_linter_instemptycollectionlintersets_aux_1 "Lean.Linter.instEmptyCollectionLinterSets._aux_1" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.instInhabitedLinterSets", module = "Lean.Linter.Init")] pub c_l_lean_linter_instinhabitedlintersets "Lean.Linter.instInhabitedLinterSets" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.instInhabitedLinterSets._aux_1", module = "Lean.Linter.Init")] pub c_l_lean_linter_instinhabitedlintersets_aux_1 "Lean.Linter.instInhabitedLinterSets._aux_1" = { boxed(1) } }
}
