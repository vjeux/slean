//! Startup code of `Lean.Compiler.LCNF.Main` (`src/Lean/Compiler/LCNF/Main.lean`): the
//! `postponedCompileDeclsExt` extension, with the lambdas its `initFn` registers as exported
//! entries (spec 002 FR26), and `compileDeclsRef.set main`. Ported by kernel perf (the Sym/LCNF
//! startup slice, for compiler-ir's startup work).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compiler::lcnf::main::{
    PostponedCompileDecls, PostponedCompileDeclsApi as _,
};

crate::static_name! {
    POSTPONED_COMPILE_DECLS_EXT = "Lean.Compiler.LCNF.postponedCompileDeclsExt";
}

lean_obj::import! {
    /// `postponedCompileDeclsExt`'s `addEntryFn`, also its replay's `add` (`initFn._lam_0`).
    pap fn add_entry_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Main_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_Main_842986268____hygCtx___hyg_2_" / 2;
    /// Its `addImportedFn` (`initFn._lam_1`).
    pap fn add_imported_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Main_0__Lean_Compiler_LCNF_initFn___lam__1_00___x40_Lean_Compiler_LCNF_Main_842986268____hygCtx___hyg_2____boxed" / 1;
    /// Its `toArrayFn` (`initFn._lam_2`).
    pap fn to_array_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Main_0__Lean_Compiler_LCNF_initFn___lam__2_00___x40_Lean_Compiler_LCNF_Main_842986268____hygCtx___hyg_2_" / 1;
    /// Its `exportEntriesFnEx?` (`initFn._lam_3`).
    pap fn export_entries_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Main_0__Lean_Compiler_LCNF_initFn___lam__3_00___x40_Lean_Compiler_LCNF_Main_842986268____hygCtx___hyg_2____boxed" / 3;
    /// Its replay's filter (`initFn._lam_4`).
    pap fn replay_filter() -> Closure = "l___private_Lean_Compiler_LCNF_Main_0__Lean_Compiler_LCNF_initFn___lam__4_00___x40_Lean_Compiler_LCNF_Main_842986268____hygCtx___hyg_2____boxed" / 2;
    /// `SimplePersistentEnvExtension.replayOfFilter p f` (its two type arguments erased).
    pap fn replay_of_filter(t0: Obj, t1: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
    /// `Lean.Compiler.LCNF.main`, which `compileDeclsRef` holds.
    pap fn main_closure() -> Closure = "l_Lean_Compiler_LCNF_main___boxed" / 5;
}

lean_obj::global! {
    /// `compileDeclsRef : IO.Ref (Array Name → Options → CoreM Unit)` (`src/Lean/CoreM.lean`).
    pub static COMPILE_DECLS_REF: Obj = "l_Lean_compileDeclsRef";
}

/// `NameMap`'s `Name.quickCmp` order.
fn name_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// `l.toArray`.
fn list_to_array(l: Obj) -> LArray<Obj> {
    use lean_types::containers::ListApi as _;
    LArray::from_iter(lean_types::List::<Obj>::from_obj(l).iter().cloned())
}

/// `builtin_initialize postponedCompileDeclsExt : SimplePersistentEnvExtension
/// PostponedCompileDecls (NameMap PostponedCompileDecls) ← registerSimplePersistentEnvExtension
/// {…}`: its `initFn` (`name := decl_name%`, `asyncMode := .sync`, the replay over
/// `SimplePersistentEnvExtension.replayOfFilter`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_postponed_compile_decls_ext() -> Result<Obj, IoError> {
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
        POSTPONED_COMPILE_DECLS_EXT.get().clone(),
        add_entry_fn().into_obj(),
        add_imported_fn().into_obj(),
        to_array_fn().into_obj(),
        lean_types::Option::some(export_entries_fn().into_obj()),
        AsyncMode::sync(),
        lean_types::Option::some(replay.into_obj()),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        Shared::new(lean_containers::tree_map::raw::empty()).into_inner(),
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `addEntryFn s e := e.declNames.foldl (·.insert · e) s` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._lam_0._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2"
)]
pub fn init_fn_lam_0(s: Obj, e: Obj) -> Obj {
    let names = PostponedCompileDecls::cast_ref(&e).decl_names().clone();
    names.iter().fold(s, |s, n| {
        lean_containers::tree_map::raw::insert(&name_cmp, s, n.clone().into_obj(), e.clone())
    })
}

/// `addImportedFn _ := {}` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._lam_1._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_1(_imported: &Obj) -> Obj {
    lean_containers::tree_map::raw::empty()
}

/// `toArrayFn es := es.toArray` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._lam_2._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2"
)]
pub fn init_fn_lam_2(es: Obj) -> Obj {
    list_to_array(es).into_obj()
}

/// `exportEntriesFnEx? _ _ es := { exported := #[], server := #[], «private» := es.toArray }`
/// (`initFn._lam_3`: `leanir` imports the target module privately).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._lam_3._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(_env: &Obj, _s: &Obj, es: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    OLeanEntries::<LArray<Obj>>::mk(LArray::new(), LArray::new(), list_to_array(es)).into_obj()
}

/// The replay's filter `fun s e => !e.declNames.any s.contains` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._lam_4._@.Lean.Compiler.LCNF.Main.842986268._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_4(s: &Obj, e: &Obj) -> u8 {
    let names = PostponedCompileDecls::cast_ref(e).decl_names();
    u8::from(
        !names
            .iter()
            .any(|n| lean_containers::tree_map::raw::get_entry(&name_cmp, s, n.as_obj()).is_some()),
    )
}

/// `builtin_initialize compileDeclsRef.set main`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Main.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.Main.1576105425._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_compile_decls_ref() -> Result<Obj, IoError> {
    let r = lean_obj::monad::LeanRef::<Obj>::new(COMPILE_DECLS_REF.get().clone())
        .expect("compileDeclsRef: an IO.Ref");
    r.set(Shared::new(main_closure().into_obj()).into_inner());
    Ok(Obj::boxed(0))
}
