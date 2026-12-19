//! Startup code of `Lean.Compiler.LCNF.ElimDeadBranches`
//! (`src/Lean/Compiler/LCNF/ElimDeadBranches.lean`): the `functionSummariesExt` extension, with the
//! lambdas its `initFn` registers as exported entries (spec 002 FR26). Ported by kernel perf (the
//! Sym/LCNF startup slice, for compiler-ir's startup work).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::{Prod, ProdApi as _};
use slean_rt::containers::phash_map::PersistentHashMapExt as _;

/// `FunctionSummaries`: `PHashMap Name Value`.
type Summaries = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>;

crate::static_name! {
    FUNCTION_SUMMARIES_EXT = "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt";
}

lean_obj::import! {
    /// `functionSummariesExt`'s `toArrayFn` (`initFn._lam_0`).
    pap fn to_array_fn() -> Closure = "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_" / 1;
    /// Its replay's filter (`initFn._lam_1`).
    pap fn replay_filter() -> Closure = "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed" / 2;
    /// Its `exportEntriesFnEx?` (`initFn._lam_2`).
    pap fn export_entries_fn() -> Closure = "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed" / 3;
    /// Its `addImportedFn` (`initFn._lam_3`).
    pap fn add_imported_fn() -> Closure = "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed" / 1;
    /// Its `addEntryFn`, also its replay's `add` (`initFn._lam_4`).
    pap fn add_entry_fn() -> Closure = "l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_" / 2;
    /// `SimplePersistentEnvExtension.replayOfFilter p f` (its two type arguments erased).
    pap fn replay_of_filter(t0: Obj, t1: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
}

/// `{}`, the empty `FunctionSummaries`, built once.
fn empty_summaries() -> Obj {
    static V: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| Summaries::empty().into_obj());
    V.get().clone()
}

/// `#[]`, the exported and server levels, built once.
fn empty_array() -> LArray<Obj> {
    static V: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
    LArray::from_obj(V.get().clone())
}

/// `builtin_initialize functionSummariesExt : SimplePersistentEnvExtension (Name × Value)
/// FunctionSummaries ← registerSimplePersistentEnvExtension {…}`: its `initFn` (`name :=
/// decl_name%`, `asyncMode := .sync`, the replay over `SimplePersistentEnvExtension.replayOfFilter`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_function_summaries_ext() -> Result<Obj, IoError> {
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
        FUNCTION_SUMMARIES_EXT.get().clone(),
        add_entry_fn().into_obj(),
        add_imported_fn().into_obj(),
        to_array_fn().into_obj(),
        lean_types::Option::some(export_entries_fn().into_obj()),
        AsyncMode::sync(),
        lean_types::Option::some(replay.into_obj()),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(empty_summaries());
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `toArrayFn es := es.toArray` (the field's default, `initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._lam_0._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2"
)]
pub fn init_fn_lam_0(es: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// The replay's filter `(!·.contains ·.1)` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._lam_1._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_1(s: &Obj, e: &Obj) -> u8 {
    u8::from(!Summaries::cast_ref(s).contains(Name::cast_ref(Prod::<Obj, Obj>::cast_ref(e).fst())))
}

/// `exportEntriesFnEx? _ s _ := { exported := #[], server := #[], «private» := s.toArray.qsort
/// decLt }` (`initFn._lam_2`): the summaries by `Name.quickLt` (distinct names, so any sort is
/// `qsort`'s).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._lam_2._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(_env: &Obj, s: &Obj, _entries: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let mut entries: Vec<(Name, Obj)> =
        Summaries::cast_ref(s).foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    entries.sort_by(|a, b| slean_rt::containers::name::quick_cmp(&a.0, &b.0));
    let sorted = LArray::from_iter(
        entries
            .into_iter()
            .map(|(n, v)| Prod::<Obj, Obj>::new(n.into_obj(), v).into_obj()),
    );
    OLeanEntries::<LArray<Obj>>::mk(empty_array(), empty_array(), sorted).into_obj()
}

/// `addImportedFn _ := {}` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._lam_3._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(_imported: &Obj) -> Obj {
    empty_summaries()
}

/// `addEntryFn s ⟨e, n⟩ := s.insert e n` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.initFn._lam_4._@.Lean.Compiler.LCNF.ElimDeadBranches.368603888._hygCtx._hyg.2"
)]
pub fn init_fn_lam_4(s: Obj, e: Obj) -> Obj {
    let e = Prod::<Obj, Obj>::from_obj(e);
    Summaries::from_obj(s)
        .insert(Name::from_obj(e.fst().clone()), e.snd().clone())
        .into_obj()
}
