//! Port of `Lean.LibrarySuggestions.SymbolFrequency`
//! (`src/Lean/LibrarySuggestions/SymbolFrequency.lean`, Lean v4.34.1): symbol frequencies kept in a
//! persistent environment extension. A module's `.olean` records how often each constant occurs in
//! the statements of the module's own theorems (`symbolFrequencyExt`, filled at export). The
//! imported records are added up on first use and cached in `symbolFrequencyMapRef`; the current
//! module's own map is cached in `localSymbolFrequencyMapRef`.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt as _;

type R<T> = Result<T, Exception>;
type LOption<T> = lean_types::Option<T>;
/// `NameMap Nat`.
type FrequencyMap = TreeMap<Name, Nat>;

crate::static_name! {
    SYMBOL_FREQUENCY = "symbolFrequency";
}

lean_obj::import! {
    /// `symbolFrequencyExt`'s `exportEntriesFn` (`fun _ => #[]`, `initFn._lam_0`).
    pap fn export_entries_fn() -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__0_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 1;
    /// Its `statsFn` (`initFn._lam_1`).
    pap fn stats_fn() -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__1_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 1;
    /// `do return #[← cachedLocalSymbolFrequencyMap]` (`initFn._lam_2`).
    pap fn local_maps_action() -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__2_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 5;
    /// Its `exportEntriesFnEx` (`initFn._lam_3`, over [`local_maps_action`]).
    pap fn export_entries_fn_ex(action: Obj) -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__3_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 3;
    /// Its `addEntryFn` (`nofun`, `initFn._lam_4`).
    pap fn add_entry_fn() -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__4_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 2;
    /// Its `addImportedFn` (`fun mapss _ => pure mapss`, `initFn._lam_5`).
    pap fn add_imported_fn() -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__5_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 3;
    /// Its `mkInitial` (`pure ∅`, `initFn._lam_6`, over the hoisted `#[]`).
    pap fn mk_initial(initial: Obj) -> Closure = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_initFn___lam__6_00___x40_Lean_LibrarySuggestions_SymbolFrequency_3575993952____hygCtx___hyg_2____boxed" / 2;
    /// The runtime's `unreachable code` abort.
    fn lean_internal_panic_unreachable() -> Obj = "lean_internal_panic_unreachable";
}

fn quick(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `map.getD n 0`.
fn get_d(map: &FrequencyMap, n: &Name) -> Nat {
    map.get(quick, n).cloned().unwrap_or_else(|| Nat::small(0))
}

/// `map.insert n (map.getD n 0 + c)`, which is also `map.alter n fun i? => some (i?.getD 0 + c)`.
fn add_count(map: FrequencyMap, n: &Name, c: &Nat) -> FrequencyMap {
    let count = get_d(&map, n).add(c);
    map.insert(quick, n.clone(), count)
}

/// A `builtin_initialize` reference (`IO.Ref (Option (NameMap Nat))`).
fn cache_ref(r: &Obj) -> LeanRef<Obj> {
    LeanRef::new(r.clone()).expect("an IO.Ref")
}

/// The map cached in `r`, if any.
fn cached(r: &Obj) -> Option<FrequencyMap> {
    LOption::<FrequencyMap>::from_obj(cache_ref(r).get())
        .get()
        .cloned()
}

/// Caches `map` in `r` (`r.set (some map)`).
fn cache(r: &Obj, map: &FrequencyMap) {
    cache_ref(r).set(LOption::some(map.clone()).into_obj());
}

/// spec 031 FR66: clears the process-global library-suggestion caches between `lean --lake-worker`
/// requests so one module's `localSymbolFrequencyMapRef` never leaks into the next module's
/// `symbolFrequency` `.olean` extension entries (and imported maps don't outlive their environment).
pub fn reset_caches() {
    let none = LOption::<Obj>::none().into_obj();
    for r in [
        crate::lean_globals::lean::library_suggestions::symbol_frequency::LOCAL_SYMBOL_FREQUENCY_MAP_REF.get(),
        crate::lean_globals::lean::library_suggestions::symbol_frequency::SYMBOL_FREQUENCY_MAP_REF.get(),
        crate::lean_globals::lean::library_suggestions::sine_qua_non::SINE_QUA_NON_TRIGGERS_REF.get(),
    ] {
        cache_ref(r).set(none.clone());
    }
}

/// `Lean.LibrarySuggestions.localSymbolFrequencyMap`: for each constant, the number of the current
/// module's theorems (not denied premises) whose statement mentions it, ignoring instance arguments
/// and proofs.
#[lean_obj::lean_export("Lean.LibrarySuggestions.localSymbolFrequencyMap", boxed)]
pub fn local_symbol_frequency_map(m: &mut MetaM<'_>) -> R<FrequencyMap> {
    use crate::meta::basic::MetaOps as _;
    use lean_types::lean::data::s_map::SMapApi as _;
    let env = m.env();
    let constants = crate::env::environment::constants(env.clone());
    // `env.constants.map₂.foldlM`: the module's own constants, in the trie's order.
    let local: Vec<(Name, lean_types::lean::declaration::ConstantInfo)> =
        slean_rt::containers::phash_map::foldl_obj(constants.map2(), Vec::new(), |mut v, n, ci| {
            v.push((
                Name::clone(n),
                lean_types::lean::declaration::ConstantInfo::clone(ci),
            ));
            v
        });
    let one = Nat::small(1);
    let mut acc = FrequencyMap::empty();
    for (n, ci) in local {
        if super::basic::is_denied_premise(env.clone(), n.clone(), false)
            || !crate::core::original_const_kind::was_originally_theorem(env.clone(), n)
        {
            continue;
        }
        // `ci.type.foldRelevantConstants (init := acc) fun n' acc => return acc.alter n' fun i? =>
        // some (i?.getD 0 + 1)`.
        let r = super::basic::fold_relevant_constants_with(
            m,
            crate::data::vocab::declaration::ci_type(&ci),
            acc.into_obj(),
            &mut |_, c, acc| Ok(add_count(FrequencyMap::from_obj(acc), &c, &one).into_obj()),
        )?;
        acc = FrequencyMap::from_obj(r);
    }
    Ok(acc)
}

/// `cachedLocalSymbolFrequencyMap`: [`local_symbol_frequency_map`], computed on first use and then
/// cached (it is meant for export, once every declaration is elaborated).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.cachedLocalSymbolFrequencyMap",
    boxed
)]
pub fn cached_local_symbol_frequency_map(m: &mut MetaM<'_>) -> R<FrequencyMap> {
    let r = crate::lean_globals::lean::library_suggestions::symbol_frequency::LOCAL_SYMBOL_FREQUENCY_MAP_REF.get();
    if let Some(map) = cached(r) {
        return Ok(map);
    }
    let map = local_symbol_frequency_map(m)?;
    cache(r, &map);
    Ok(map)
}

/// `Lean.LibrarySuggestions.localSymbolFrequency n`: `n`'s count in the cached local map, else 0.
#[lean_obj::lean_export("Lean.LibrarySuggestions.localSymbolFrequency", boxed)]
pub fn local_symbol_frequency(m: &mut MetaM<'_>, n: &Name) -> R<Nat> {
    Ok(get_d(&cached_local_symbol_frequency_map(m)?, n))
}

/// `(← cachedLocalSymbolFrequencyMap).getD n 0`'s lookup, specialized in `localSymbolFrequency`
/// (`SineQuaNon` calls it too): `m`'s value at `k` (`Name.quickCmp`), else `default`.
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.Const.getD._at_.Lean.LibrarySuggestions.localSymbolFrequency.spec_0._redArg",
    boxed
)]
pub fn local_frequency_get_d(m: &Obj, k: &Obj, default: &Obj) -> Obj {
    frequency_get_d(m, k, default)
}

/// `m.getD k default` on a `NameMap`.
fn frequency_get_d(m: &Obj, k: &Obj, default: &Obj) -> Obj {
    let cmp = |a: &Obj, b: &Obj| quick(Name::cast_ref(a), Name::cast_ref(b));
    slean_rt::containers::tree_map::raw::get_entry(&cmp, m, k)
        .map_or_else(|| default.clone(), |(_, v)| v.clone())
}

/// `Core.Context` of `unsafeRunMetaM`: `{ fileName := "symbolFrequency", fileMap := default,
/// maxHeartbeats := 0 }`, every other field its default.
fn run_context() -> lean_types::lean::core_m::Context {
    use lean_types::lean::core_m::{Context, ContextApi as _};
    Context::mk(
        lean_obj::LString::new("symbolFrequency"),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
        Nat::small(0),
        Nat::small(1000),
        lean_types::init::prelude::Syntax::missing(),
        Name::anonymous(),
        lean_types::List::nil(),
        Nat::small(0),
        Nat::small(0),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        false,
        LOption::none(),
        false,
        crate::data::data::name_map::basic::name_hash_set_empty(),
    )
}

/// `Core.State` of `unsafeRunMetaM`: `{ env }`, every other field its default.
fn run_state(env: LeanEnvironment) -> lean_types::lean::core_m::State {
    use lean_types::lean::core_m::{
        Cache, CacheApi as _, DeclNameGeneratorApi as _, StateApi as _,
    };
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    lean_types::lean::core_m::State::mk(
        env,
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::small(1)),
        lean_types::init::meta_types::NameGenerator::mk(
            Name::str(Name::anonymous(), lean_obj::LString::new("_uniq")),
            Nat::small(1),
        ),
        lean_types::lean::core_m::DeclNameGenerator::mk(
            Name::anonymous(),
            Nat::small(1),
            lean_types::List::nil(),
        ),
        TraceState::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ),
        Cache::mk(PersistentHashMap::empty(), PersistentHashMap::empty()),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        InfoState::mk(
            true,
            PersistentHashMap::empty(),
            PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ),
        LArray::new(),
    )
}

/// `Meta.MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(core: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `env.unsafeRunMetaM x` (private, its `_redArg` form; `SineQuaNon` calls it too): the `MetaM`
/// action `x` run with nothing but `env`, outside the exporting scope and without a heartbeat
/// limit. On an error it panics with the error's message and returns `inst`'s default.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.Environment.unsafeRunMetaM",
    erased = [0],
    boxed,
    red_arg(x1 borrowed, x2, x3),
    red_arg_boxed
)]
pub fn unsafe_run_meta_m(inst: &Obj, env: LeanEnvironment, x: Obj) -> Obj {
    let action =
        Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>([x], 0, |c, caps, _| {
            run_meta(c, |m| {
                crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
                    Closure::cast_ref(&caps[0])
                        .call(m, Vec::new())
                        .map_err(Exception::from_obj)
                })
            })
            .map_err(Value::into_obj)
        });
    match crate::env::core_m_ops::core_m_run(action.into_obj(), run_context(), run_state(env)) {
        Ok(p) => p.fst().clone(),
        Err(ex) => run_failed(inst, ex), // not a Lean exception: `unsafeEIO`'s final `Except`
    }
}

/// `unsafeRunMetaM`'s error case: `panic! (← unsafeIO ex.toMessageData.toString)` (a message's
/// `toString` cannot fail), then `inst`'s default.
fn run_failed(inst: &Obj, ex: Exception) -> Obj {
    let msg = crate::core::rt::imports::message_data_to_string(
        crate::core::rt::imports::exception_to_message_data(ex),
    );
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &lean_obj::LString::new("Lean.LibrarySuggestions.SymbolFrequency"),
        &lean_obj::LString::new(
            "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.Environment.unsafeRunMetaM",
        ),
        Nat::small(75),
        Nat::small(24),
        &msg,
    );
    slean_init::core_data::init::prelude::panic(Inhabited::<Obj>::cast_ref(inst), msg)
}

/// `builtin_initialize localSymbolFrequencyMapRef : IO.Ref (Option (NameMap Nat)) ← IO.mkRef none`
/// (SymbolFrequency.lean:39).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.SymbolFrequency.224017424._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_local_symbol_frequency_map_ref() -> Result<Obj, IoError> {
    Ok(LeanRef::<Obj>::alloc(Obj::boxed(0)).as_obj().clone())
}

/// `builtin_initialize symbolFrequencyMapRef : IO.Ref (Option (NameMap Nat)) ← IO.mkRef none`
/// (SymbolFrequency.lean:105).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.SymbolFrequency.2997076389._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_symbol_frequency_map_ref() -> Result<Obj, IoError> {
    Ok(LeanRef::<Obj>::alloc(Obj::boxed(0)).as_obj().clone())
}

/// `builtin_initialize symbolFrequencyExt : PersistentEnvExtension (NameMap Nat) Empty (Array (Array
/// (NameMap Nat))) ← registerPersistentEnvExtension {…}` (SymbolFrequency.lean:89): its `initFn`.
/// The extension stores each module's local map at export and keeps the imported ones as they are.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_symbol_frequency_ext() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        SYMBOL_FREQUENCY.get().clone(),
        mk_initial(LArray::<Obj>::new().into_obj()).into_obj(),
        add_imported_fn().into_obj(),
        add_entry_fn().into_obj(),
        export_entries_fn_ex(local_maps_action().into_obj()).into_obj(),
        stats_fn().into_obj(),
        AsyncMode::main_only(),
        LOption::none(),
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_fn().into_obj());
    // `Inhabited σ`, unused by the registration (the compiled `_redArg` drops it).
    let inhabited = Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(Value::into_obj)
}

/// `exportEntriesFn := fun _ => #[]`, the field's default (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_0._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(_s: &Obj) -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `statsFn := fun _ => "symbol frequency extension"` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_1._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_1(_s: &Obj) -> Obj {
    lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
        "symbol frequency extension",
    ))
    .into_obj()
}

/// `do return #[← cachedLocalSymbolFrequencyMap]` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_2._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn init_fn_lam_2(m: &mut MetaM<'_>) -> R<LArray<FrequencyMap>> {
    Ok(LArray::from_vec(vec![cached_local_symbol_frequency_map(
        m,
    )?]))
}

/// `exportEntriesFnEx := fun env _ => unsafe .uniform (env.unsafeRunMetaM do return #[←
/// cachedLocalSymbolFrequencyMap])`: the module's local map at every level (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_3._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(action: Obj, env: LeanEnvironment, _s: &Obj) -> Obj {
    uniform_entries(unsafe_run_meta_m(
        &LArray::<Obj>::new().into_obj(),
        env,
        action,
    ))
}

/// `.uniform ents`: the same entries exported, for the server and private.
fn uniform_entries(ents: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = LArray::<Obj>::from_obj(ents);
    OLeanEntries::<LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `addEntryFn := nofun`: no entry exists (`Empty`, `initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_4._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_4(_s: &Obj, _e: u8) -> Obj {
    lean_internal_panic_unreachable()
}

/// `addImportedFn := fun mapss _ => pure mapss` (`initFn._lam_5`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_5._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_5(mapss: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(mapss))
}

/// `mkInitial := pure ∅` (`initFn._lam_6`, over the hoisted `#[]`).
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.initFn._lam_6._@.Lean.LibrarySuggestions.SymbolFrequency.3575993952._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_6(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `symbolFrequencyExt.getState env`: the imported modules' maps, module by module.
fn imported_maps(env: &LeanEnvironment) -> LArray<LArray<FrequencyMap>> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext =
        crate::lean_globals::lean::library_suggestions::symbol_frequency::SYMBOL_FREQUENCY_EXT
            .get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let async_mode = ext.to_env_extension().async_mode().clone();
    LArray::from_obj(crate::env::environment::persistent_get_state(
        Inhabited::<Obj>::from_obj(LArray::<Obj>::new().into_obj()),
        ext,
        env.clone(),
        &async_mode,
        Name::anonymous(),
    ))
}

/// `instZeroNameMapNat`, the module's local `Zero (NameMap Nat)`: `⟨∅⟩`.
#[lean_obj::lean_export(
    "_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.instZeroNameMapNat",
    module = "Lean.LibrarySuggestions.SymbolFrequency"
)]
pub fn inst_zero_name_map_nat() -> FrequencyMap {
    FrequencyMap::empty()
}

/// `Lean.LibrarySuggestions.symbolFrequencyMap`: the sum of the imported modules' maps (`x + y`
/// adds `y`'s counts into `x`, in `y`'s order), computed on first use and then cached.
#[lean_obj::lean_export(
    "Lean.LibrarySuggestions.symbolFrequencyMap",
    boxed,
    red_arg(x1 borrowed, void),
    red_arg_boxed
)]
pub fn symbol_frequency_map(c: &mut CoreM<'_>) -> R<FrequencyMap> {
    use crate::core::rt::core_m::CoreOps as _;
    let r =
        crate::lean_globals::lean::library_suggestions::symbol_frequency::SYMBOL_FREQUENCY_MAP_REF
            .get();
    if let Some(map) = cached(r) {
        return Ok(map);
    }
    let mut acc = FrequencyMap::empty();
    for maps in imported_maps(&c.env()).iter() {
        for map in maps.iter() {
            acc = map.foldl(acc, |acc, n, count| add_count(acc, n, count));
        }
    }
    cache(r, &acc);
    Ok(acc)
}

/// `Lean.LibrarySuggestions.symbolFrequency n`: `n`'s count in [`symbol_frequency_map`], else 0.
#[lean_obj::lean_export(
    "Lean.LibrarySuggestions.symbolFrequency",
    boxed,
    red_arg(x0 borrowed, x2 borrowed, void),
    red_arg_boxed
)]
pub fn symbol_frequency(c: &mut CoreM<'_>, n: &Name) -> R<Nat> {
    Ok(get_d(&symbol_frequency_map(c)?, n))
}
