//! Startup code of `Lean.Compiler.LCNF.SpecInfo` (`src/Lean/Compiler/LCNF/SpecInfo.lean`): the
//! `specExtension` extension, with the lambdas its `initFn` registers as exported entries (spec
//! 002 FR26). Ported by kernel perf (the Sym/LCNF startup slice, for compiler-ir's startup work).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compiler::lcnf::spec_info::{
    SpecEntry, SpecEntryApi as _, SpecState, SpecStateApi as _,
};
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

type SpecMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, SpecEntry>;

crate::static_name! {
    SPEC_EXTENSION = "Lean.Compiler.LCNF.specExtension";
}

lean_obj::import! {
    /// `SpecState.addEntry`, `specExtension`'s `addEntryFn` and its replay's `add`.
    pap fn add_entry_fn() -> Closure = "l_Lean_Compiler_LCNF_SpecState_addEntry" / 2;
    /// Its `toArrayFn` (`initFn._lam_0`).
    pap fn to_array_fn() -> Closure = "l___private_Lean_Compiler_LCNF_SpecInfo_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_SpecInfo_3827028689____hygCtx___hyg_2_" / 1;
    /// Its replay's filter (`initFn._lam_1`).
    pap fn replay_filter() -> Closure = "l___private_Lean_Compiler_LCNF_SpecInfo_0__Lean_Compiler_LCNF_initFn___lam__1_00___x40_Lean_Compiler_LCNF_SpecInfo_3827028689____hygCtx___hyg_2____boxed" / 2;
    /// Its `addImportedFn` (`initFn._lam_2`).
    pap fn add_imported_fn() -> Closure = "l___private_Lean_Compiler_LCNF_SpecInfo_0__Lean_Compiler_LCNF_initFn___lam__2_00___x40_Lean_Compiler_LCNF_SpecInfo_3827028689____hygCtx___hyg_2____boxed" / 1;
    /// `SimplePersistentEnvExtension.replayOfFilter p f` (its two type arguments erased).
    pap fn replay_of_filter(t0: Obj, t1: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
}

/// `{}`, the default `SpecState` (`instInhabitedSpecState.default`), built once.
fn empty_spec_state() -> Obj {
    static V: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| SpecState::mk(SpecMap::empty().into_obj()).into_obj());
    V.get().clone()
}

/// `builtin_initialize specExtension : SimplePersistentEnvExtension SpecEntry SpecState ←
/// registerSimplePersistentEnvExtension {…}`: its `initFn` (`name := decl_name%`, `asyncMode :=
/// .sync`, no `exportEntriesFnEx?`, the replay over `SimplePersistentEnvExtension.replayOfFilter`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.SpecInfo.3827028689._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_spec_extension() -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let replay = replay_of_filter(
        Obj::boxed(0),
        Obj::boxed(0),
        replay_filter().into_obj(),
        add_entry_fn().into_obj(),
    );
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Obj, Obj>(
        SPEC_EXTENSION.get().clone(),
        add_entry_fn().into_obj(),
        add_imported_fn().into_obj(),
        to_array_fn().into_obj(),
        lean_types::Option::none(),
        AsyncMode::sync(),
        lean_types::Option::some(replay.into_obj()),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(empty_spec_state());
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `toArrayFn s := sortEntries s.toArray` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.SpecInfo.3827028689._hygCtx._hyg.2"
)]
pub fn init_fn_lam_0(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    let es = LArray::from_iter(lean_types::List::<SpecEntry>::from_obj(es).iter().cloned());
    crate::compiler::lcnf::spec_info::entries::sort_entries(es).into_obj()
}

/// The replay's filter `(!·.specInfo.contains ·.declName)` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.initFn._lam_1._@.Lean.Compiler.LCNF.SpecInfo.3827028689._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_1(s: &Obj, e: &Obj) -> u8 {
    let m = SpecMap::cast_ref(SpecState::cast_ref(s).spec_info());
    u8::from(!m.contains(SpecEntry::cast_ref(e).decl_name()))
}

/// `addImportedFn _ := {}` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.initFn._lam_2._@.Lean.Compiler.LCNF.SpecInfo.3827028689._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(_imported: &Obj) -> Obj {
    empty_spec_state()
}
